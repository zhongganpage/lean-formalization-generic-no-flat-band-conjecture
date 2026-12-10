# Lean Formalization of the Generic Result on the No Flat Band Conjecture of Second Order Periodic Operators

Let $d\ge 1$ and $\mathbb T^d=\mathbb R^d/\mathbb Z^d$. Fix a real potential $V\in L^\infty(\mathbb T^d)$. For a bounded, measurable, real symmetric matrix field $A$ on $\mathbb T^d$, write $L_A=-\nabla\cdot(A\nabla)+V$ for the operator on $\mathbb R^d$ with the coefficients extended periodically. We call $A$ uniformly elliptic if $A(x)\ge aI$ almost everywhere for some $a>0$.

For a real phase $k\in\mathbb R^d/(2\pi\mathbb Z^d)$, let $L_A(k)$ be the Bloch fibre on periodic cell functions, obtained by replacing $-i\nabla$ with $-i\nabla+k$. An energy $E\in\mathbb R$ is **flat** if $E$ is an eigenvalue of $L_A(k)$ for every real phase $k$. Lean expresses these eigenvalues through the weak equation on the fibre form domain.

## Theorem 1. Varying one constant diagonal entry

Let $A$ be uniformly elliptic, let $e_j$ be any coordinate vector, and put $A_s=A+s e_je_j^{\mathsf T}$. A parameter $s\in\mathbb R$ is admissible when $A_s$ is uniformly elliptic. For all but countably many admissible $s$, the spectra of $L_{A_s}(0)$ and $L_{A_s}(\pi e_j)$ are disjoint. Hence $L_{A_s}$ has no flat bands. On each compact set of admissible parameters and each bounded energy interval, there are only finitely many pairs $(s,E)$ for which $E$ belongs to both fibre spectra.

The same conclusions hold for $A_s=A+sI$, with the same two phases. The Lean declarations are [`oneEntry_theorem`](FlatBands/TorusFormalization.lean#L53) and [`identity_perturbation_theorem`](FlatBands/IdentityTheorem.lean#L136).

## Theorem 2. Generic absence of flat bands

For each fixed $V$, the set of uniformly elliptic tensors $A$ for which $L_A$ has no flat energy is a **dense $G_\delta$** in the $L^\infty$ topology. The same holds in the periodic $C^m$ topology for each integer $m\ge 0$ and in the periodic $C^\infty$ topology. The conclusion also holds in the relative topology on the classes $aI\le A\le bI$ with fixed bounds $0<a<b<\infty$, in each of these coefficient spaces.

These results are verified in Lean by [`generic_noFlat_Linfty`](FlatBands/Genericity/Genericity.lean#L60), [`generic_noFlat_Cm`](FlatBands/Genericity/SmoothGenericity.lean#L16), [`generic_noFlat_Linfty_box`](FlatBands/Genericity/Box.lean#L178), and [`generic_noFlat_Cm_box`](FlatBands/Genericity/SmoothBox.lean#L77). Import `FlatBands` to access all of the declarations in the namespace `FlatBands.TorusFibre`.

The manuscript *Generic absence of flat bands under a one-entry perturbation* also proves the finite-Fourier conclusion. When the entries of $A$ are trigonometric polynomials with frequencies in a prescribed finite set, the tensors with no flat energy form a dense $G_\delta$ of full Lebesgue measure in the uniformly elliptic part of that coefficient space. This holds with free mean and with the mean fixed to any positive definite matrix. Lebesgue measure is taken in the independent real Fourier coefficients that can vary. The manuscript also covers the singleton class $a=b$ in the ellipticity-box assertion.

## Research notes

- [Proof strategy guide](NO_FLAT_BAND_PROOF_CLUSTERS.md) groups 577 numbered classes into 16 strategies and explains when to use each one.
- [Class ledger](NO_FLAT_BAND_CLASSES.md) records the detailed arguments, including conditional results and open cases. The ledger is large. [Open or download the raw Markdown](NO_FLAT_BAND_CLASSES.md?raw=1) if GitHub omits the formatted preview.

Some links in these notes refer to working papers and research files outside this repository.

## Catalogue formalization

The [entry-to-class correspondence](catalogue-lean/README.md#entry-to-class-correspondence) links all 75 completed entries to their catalogue statements and verified Lean declarations. The standalone package is in [`catalogue-lean/acoustic-lean`](catalogue-lean/acoustic-lean/).

The verified Round 84 checkpoint covers **75 of 749 catalogue entries (10.01%)** and completes the **75-entry milestone (100%)**. The pinned Lean build checked 2,823 modules. The audit checked 11,663 declarations and 18 runtime fixtures.

## Proof of genericity

Write $F_N$ for the set of coefficients with a flat energy in $[-N,N]$. For a fixed phase, the shifted coercive form depends continuously on the coefficient in operator norm. Its inverse gives a norm-continuous compact resolvent, so the graph of fibre eigenvalues is closed. Intersecting the graphs over every phase gives the graph of flat energies. Projection onto coefficient space preserves closedness after restricting energy to the compact interval $[-N,N]$. Thus the no-flat locus is $\bigcap_{N\geq1}F_N^c$.

For density, the identity-shift result leaves at most countably many exceptional $s$ on each admissible line $A+sI$. This yields nonexceptional positive shifts arbitrarily close to zero. Inside a closed box, $(1-t)A+taI$ satisfies the lower bound and leaves room $t(b-a)$ below the upper bound. A smaller positive nonexceptional shift therefore stays in the box.

The periodic $C^m$ model uses continuous entries on the torus whose Euclidean lifts are $C^m$. Its topology controls the uniform norm of each entry and of every derivative through order $m$ on the compact unit cube. For density in this topology, the change in the $C^m$ norm under a constant shift is just the size of the shift. The genericity proofs are in [FlatBands/Genericity](FlatBands/Genericity).

## Reproduce the verification

The project pins Lean `4.34.0-rc2` and mathlib commit `661ab0bdd38137bee88d60f44a8dd9ff1978a9c9`. In this directory run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The six `#print axioms` commands in `Audit.lean` each report `propext`, `Classical.choice`, and `Quot.sound`. The original archive pinned Lean `4.33.1`. Its 30 original source files were independently compiled unchanged with the toolchain above. This edition retains the 29 original files under `FlatBands/` byte-for-byte, adds the coefficient-space proofs, and updates the root import and dependency pins.
