const assert = require("node:assert/strict");
const unique = require(process.argv[2]);
for (const input of [[], ["a"], ["b", "a", "b"], ["", "x", "x", ""], ["☀", "☀", "☂"]]) {
    const before = input.slice();
    const expected = input.filter((v, i) => input.indexOf(v) === i);
    assert.deepEqual(unique(input), expected);
    assert.deepEqual(input, before);
}
console.log("PASS 5 stable uniqueness cases");
