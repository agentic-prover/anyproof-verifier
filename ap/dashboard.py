"""Generate a private, standalone HTML snapshot. Never run a project command."""
import json
import webbrowser
from pathlib import Path
from datetime import datetime
from . import daily, gate, team


def render(db, output, no_open):
    rows = daily.review(db, [])
    data = dict(project=db.root.name, time=datetime.now().astimezone().strftime("%d %b %Y · %H:%M %Z"),
                rows=rows, actions=daily.ACTIONS)
    payload = json.dumps(data,ensure_ascii=True).replace("<","\\u003c").replace(">","\\u003e").replace("&","\\u0026")
    target = Path(output).absolute() if output else gate.safe(db.root,".anyproof/dashboard.html")
    template = Path(__file__).with_name("dashboard.html").read_text()
    if not output and target.exists() and not target.read_bytes().startswith(b"<!doctype html><!-- AnyProof -->"):
        raise ValueError("existing dashboard differs, use --output NEW.html")
    team.save(target,template.replace("__DATA__",payload),replace=not output and target.exists())
    print(target)
    if not no_open:
        webbrowser.open(target.as_uri())
    return 0
