# Class 52 executable endpoint replay

Lean 4.34.0-rc2 evaluated the exact dyadic interval LDL checker for all 28 source endpoints on December 8, 2026. All endpoints returned `pass true` in the source pivot order. The focused run covered both 258-mode endpoints of panel 3. The subsequent size-ordered run covered the other 26 endpoints and ended with `failures 0` and process exit code 0.

The checker uses the original rational matrix entries scaled by 50 and outward-rounded interval arithmetic on the grid of unit $2^{-72}$. Each recorded endpoint passed the dimension, negative pivot count and strict pivot margin tests. The negative count column applies to both endpoints.

| Panel | Modes | Negative pivots | Upper min. absolute tick | Lower min. absolute tick | Upper ms | Lower ms |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 580 | 0 | 410551785246512460397092 | 37599290371916046490073 | 172205 | 378682 |
| 2 | 576 | 1 | 57285002981539898572841 | 207281490996081144553720 | 127184 | 379157 |
| 3 | 258 | 1 | 72686343649478964679517 | 2091547532117515911091 | 15880 | 55608 |
| 4 | 298 | 2 | 329455157386318975717749 | 711121328661141945071729 | 27565 | 72469 |
| 5 | 298 | 3 | 20736849323951180386432 | 22342546731430012872151 | 17673 | 74147 |
| 6 | 376 | 2 | 661542338427955895747304 | 391039075319965782647482 | 41656 | 126497 |
| 7 | 338 | 4 | 8555216853565501361673 | 20885724334164610899042 | 26909 | 89334 |
| 8 | 412 | 4 | 328480861440074425118459 | 273235466271240453534455 | 59416 | 137681 |
| 9 | 387 | 5 | 18579101391082861209499 | 11943032702630053109556 | 69855 | 168263 |
| 10 | 378 | 7 | 14341654064750153059134 | 194807222972607244773173 | 35378 | 129737 |
| 11 | 464 | 7 | 296958312819653541067822 | 102924728919758997818966 | 115286 | 224722 |
| 12 | 640 | 10 | 166880021259891004842724 | 137085714022570117700271 | 220376 | 479931 |
| 13 | 683 | 12 | 214721174266976481771498 | 25418579048296242644494 | 430014 | 632030 |
| 14 | 1634 | 14 | 341181426237091520069821 | 116187484880045423041191 | 3631146 | 5396079 |

These results are execution evidence for the literal Lean checker. `Class52IntervalPanelInertia` proves that checker acceptance implies the exact endpoint inertia. Ordinary-kernel evaluation of the 28 full acceptance Booleans remains open.

## Verbatim evidence and runner sources

| File | SHA-256 |
| --- | --- |
| [Class52PanelReplayOrdered-progress.log](Class52PanelReplayOrdered-progress.log) | `32bbd38dc39ae81e1bb446e54eb9ab00cea210c1b6f42069423bca1bbcc95e0f` |
| [Class52PanelReplaySmoke-progress.log](Class52PanelReplaySmoke-progress.log) | `a81242103775ebdd2c77c364b414954d482964d9963fd6e61c348a6d057029ac` |
| [Class52PanelReplayOrderedRun.lean](Class52PanelReplayOrderedRun.lean) | `071095113bda0d97fd17550f567658f3f492d0f2c99f2e673dc5c3ad3bd47eb8` |
| [Class52PanelReplaySmokeRun.lean](Class52PanelReplaySmokeRun.lean) | `fb5a05a5dd91a24b93d0a0681521a79ebe27963d2e7d182bdd52b07854cec17e` |
