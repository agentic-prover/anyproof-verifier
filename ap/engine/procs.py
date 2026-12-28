"""Running a program under a time limit without leaving anything behind.

subprocess.run stops only the program itself; whatever that program started goes on, and a function that never
returns would run for ever. Here the program gets a process group of its own, and the whole group is ended. A
program started this way may itself use this module (the hook runs a check, the check runs a test program), so a
group is first asked to end (SIGTERM), which passes the request on, and then made to.

When AnyProof itself is killed from outside, no code of its own runs any more. For that case every program also
gets a limit on processor time from the operating system, which each process it starts inherits: `sh` sets it and
then becomes the program, so the process number and the exit code are the program's own.

Every program that analyses or runs user code is started through `run`, `call` or `Popen` of this module.
"""
import os
import shutil
import signal
import subprocess
import threading
import time
import weakref

RUNNING = weakref.WeakSet()
UNTIL = [None]          # a moment (time.time()) after which every program counts as not finished in time
CORES = 8               # a program may use this many processors for its whole time limit
UNSTATED = 1800         # the limit, in seconds, behind the processor limit of a Popen that names none


def _stop(pid, sig):
    try:
        os.killpg(pid, sig)
    except (ProcessLookupError, PermissionError):
        pass


def _asked_to_end(number, frame):
    for p in list(RUNNING):
        if p.returncode is None:
            _stop(p.pid, signal.SIGKILL)
    signal.signal(number, signal.SIG_DFL)
    os.kill(os.getpid(), number)


def follow_parent():
    """For a worker process of a pool: end when the process that started it is gone. A worker waits on a queue whose other
    end it holds itself, so without this it would wait, or compute, for ever after a check was cut off."""
    parent = os.getppid()

    def watch():
        while os.getppid() == parent:
            time.sleep(1)
        for p in list(RUNNING):
            if p.returncode is None:
                _stop(p.pid, signal.SIGKILL)
        os._exit(1)

    threading.Thread(target=watch, name="follow-parent", daemon=True).start()


def limited(argv, seconds, cwd=None, env=None):
    """`argv` with the processor limit. A program that does not exist is reported as Popen reports it."""
    argv = [os.fspath(a) for a in argv]
    name = argv[0]
    if os.sep in name:
        there = os.path.exists(os.path.join(cwd or "", name))
    else:
        there = shutil.which(name, path=(env or os.environ).get("PATH"))
    if not there:
        raise FileNotFoundError(2, "No such file or directory", name)
    return ["/bin/sh", "-c", 'ulimit -t %d 2>/dev/null; exec "$@"' % (int(seconds) * CORES + 60), "sh"] + argv


class Popen(subprocess.Popen):
    """subprocess.Popen in a group of its own, with the processor limit. The caller ends the group."""

    def __init__(self, argv, *args, limit=None, **more):
        if threading.current_thread() is threading.main_thread() and signal.getsignal(signal.SIGTERM) == signal.SIG_DFL:
            signal.signal(signal.SIGTERM, _asked_to_end)
        more["start_new_session"] = True
        super().__init__(limited(argv, limit or UNSTATED, more.get("cwd"), more.get("env")), *args, **more)
        RUNNING.add(self)


def call(argv, timeout, input=None, grace=1.0, capture_output=True, check=False, **more):
    """As subprocess.run(argv, capture_output=True, timeout=timeout, ...); no input unless `input` or `stdin` is given."""
    if UNTIL[0] is not None:
        timeout = min(timeout, UNTIL[0] - time.time())
        if timeout <= 0:
            raise subprocess.TimeoutExpired(argv, 0)
    if capture_output:
        more.setdefault("stdout", subprocess.PIPE)
        more.setdefault("stderr", subprocess.PIPE)
    if input is not None:
        more["stdin"] = subprocess.PIPE
    more.setdefault("stdin", subprocess.DEVNULL)
    p = Popen(argv, limit=timeout, **more)
    try:
        out, err = p.communicate(input, timeout=timeout)
        return subprocess.CompletedProcess(argv, p.returncode, out, err)
    except BaseException:
        _stop(p.pid, signal.SIGTERM)
        try:
            p.wait(grace)
        except subprocess.TimeoutExpired:
            pass
        raise
    finally:
        _stop(p.pid, signal.SIGKILL)
        p.wait()
        for f in (p.stdin, p.stdout, p.stderr):
            if f:
                f.close()


def run(argv, limit, cwd=None, env=None, grace=1.0):
    """As subprocess.run(argv, capture_output=True, text=True, timeout=limit) with no input."""
    return call(argv, limit, cwd=cwd, env=env, grace=grace, text=True)
