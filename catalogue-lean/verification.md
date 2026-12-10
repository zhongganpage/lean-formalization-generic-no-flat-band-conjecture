# Round 84 verification

The pinned build checked 2,823 modules. The declaration audit checked 11,663 declarations and reproduced all 18 runtime fixture values. The audited axioms are `propext`, `Classical.choice`, and `Quot.sound`. The handoff records explicit mathematical inputs to the declarations.

The archive identifies the underlying Round 84 source checkpoint (SHA-256 `d82b7a98cf037992b62691663b0a152404a10ab0a3acf49103720981fc9ef620`) as the source of this package.

## Runtime fixture output

```text
true
false
true
false
true
false
true
false
true
false
true
false
100000
true
true
true
true
true
```

## Declaration audit

Run `lake env lean Audit.lean` from [the standalone package](acoustic-lean/). The archived Linux build and audit passed with zero diagnostics. The [build log](evidence/checkpoint-logs/round84-direct-build.log) and [compressed audit log](evidence/checkpoint-logs/round84-direct-audit.log.gz) record the run.

## Archived checkpoint records

Earlier development notes refer to historical logs by name. The published checkpoint evidence is in [evidence](evidence/).
