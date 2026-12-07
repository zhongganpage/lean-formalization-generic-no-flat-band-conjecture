# Lean Formalization of the Generic Result on the No Flat Band Conjecture of Second Order Periodic Operators

This Lean project formalizes Theorem 1 and the dense \(G_\delta\) assertions of Theorem 2 in *Generic absence of flat bands under a one-entry perturbation*. The dimension is positive, the potential is any fixed real \(V\in L^\infty(\mathbb T^d)\), and the principal coefficient is real symmetric and uniformly elliptic. A flat energy is a single real number in every real Bloch fibre spectrum.

## Research notes

- [Proof strategy guide](NO_FLAT_BAND_PROOF_CLUSTERS.md) groups 577 numbered classes into 16 strategies and explains when to use each one.
- [Class ledger](NO_FLAT_BAND_CLASSES.md) records the detailed arguments, including conditional results and open cases. The ledger is large. [Open or download the raw Markdown](NO_FLAT_BAND_CLASSES.md?raw=1) if GitHub omits the formatted preview.

Some links in these notes refer to working papers and research files outside this repository.

## Theorem declarations

Import `FlatBands`. The declarations below belong to the namespace `FlatBands.TorusFibre`.

| Manuscript result | Lean declaration | Conclusion |
|---|---|---|
| Theorem 1, one diagonal entry | `oneEntry_theorem` | For \(A+s e_je_j^T\), the two-fibre coincidence pairs and flat pairs are locally finite in \((s,E)\). Their projections onto the admissible parameter interval are at most countable. |
| Theorem 1, identity shift | `identity_perturbation_theorem` | The same conclusions hold for \(A+sI\). |
| Theorem 2, elliptic cone | `generic_noFlat_Linfty` | The exact no-flat locus is a dense \(G_\delta\) in the entrywise \(L^\infty\) topology. |
| Theorem 2, regular coefficients | `generic_noFlat_Cm` | The exact no-flat locus is a dense \(G_\delta\) in the periodic \(C^m\) topology, in particular for each integer \(m\geq 0\). |
| Theorem 2, bounded ellipticity | `generic_noFlat_Linfty_box` and `generic_noFlat_Cm_box` | Both genericity statements hold in the relative topology of each box \(aI\leq A\leq bI\) with \(0<a<b\). |

The coordinate argument `j : Fin n` chooses the periodic/antiperiodic comparison in Theorem 1 and witnesses positive dimension. In Theorem 2 the energy set at shift zero is independent of that coordinate, as expressed by `weakEnergies_zero_eq_blochForm`.

The verification covers the declarations in the table through the weak Bloch fibre formulation. The finite-Fourier Lebesgue measure assertions of Theorem 2 remain paper proofs.

## Proof of genericity

Write \(F_N\) for the set of coefficients with a flat energy in \([-N,N]\). For a fixed phase, the shifted coercive form depends continuously on the coefficient in operator norm. Its inverse gives a norm-continuous compact resolvent, so the graph of fibre eigenvalues is closed. Intersecting the graphs over every phase gives the graph of flat energies. Projection onto coefficient space preserves closedness after restricting energy to the compact interval \([-N,N]\). Thus the no-flat locus is \(\bigcap_{N\geq1}F_N^c\).

For density, the identity-shift part of Theorem 1 leaves at most countably many exceptional \(s\) on each admissible line \(A+sI\). This yields nonexceptional positive shifts arbitrarily close to zero. Inside a closed box, \((1-t)A+taI\) satisfies the lower bound and leaves room \(t(b-a)\) below the upper bound. A smaller positive nonexceptional shift therefore stays in the box.

The periodic \(C^m\) model uses continuous entries on the torus whose Euclidean lifts are \(C^m\). Its topology controls the uniform norm of each entry and of every derivative through order \(m\) on the compact unit cube. Adding a constant matrix leaves every positive-order derivative unchanged. All nine new source modules are under `FlatBands/Genericity/`.

## Reproduce the verification

The project pins Lean `4.34.0-rc2` and mathlib commit `661ab0bdd38137bee88d60f44a8dd9ff1978a9c9`. In this directory run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The six `#print axioms` commands in `Audit.lean` each report `propext`, `Classical.choice`, and `Quot.sound`. The original archive pinned Lean `4.33.1`. Its 30 original source files were independently compiled unchanged with the toolchain above. This edition retains the 29 original files under `FlatBands/` byte-for-byte, adds the coefficient-space proofs, and updates the root import and dependency pins.
