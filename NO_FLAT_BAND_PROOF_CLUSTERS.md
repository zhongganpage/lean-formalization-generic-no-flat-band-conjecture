# When does a periodic conductivity have no flat band?

A guide to the [class ledger](NO_FLAT_BAND_CLASSES.md) and the [supplied research summary](#supplement) for real symmetric, uniformly elliptic, period-one tensors in dimension three. The question is about a **specified tensor**. Finite Fourier support gives several effective tests and a universal low-energy interval. The all-energy question for every such tensor remains open in these sources.

**How to use this guide.** Write down the tensor, the energy range of interest, and which coefficients are actually fixed. Start with 01. Look for a symmetry or a separation using 02–03. If the tensor has recognizable Fourier coefficients, a large frequency, or a tunable parameter, use the table to choose the next test. For a particular tensor and a bounded interval, 11 is often the shortest route. The worked example shows what it takes to upgrade an interval to all energies. The source index locates the original hypotheses, constants and certificates.

## Contents and choice of test

| Order | If you can verify this feature | What the route can deliver |
| --- | --- | --- |
| [01 · Bottom of the spectrum](#c01) | An ellipticity floor, or a lower bound on the first excited state | An explicit interval for **every** tensor, with refinements |
| [02 · Exact geometry](#c02) | An invariant direction, reflection, or change to a known geometry | All energies for the exact reduction; a sector test for screw symmetry |
| [03 · Separated channels](#c03) | Common transverse eigenspaces or a return map that preserves them | All energies with the stated separation or bounds on recoupling |
| [04 · Avoiding resonances](#c04) | Transverse eigenvalues or turning channels whose simultaneous resonances can be counted | A high-energy tail; all energies with a second low-energy argument or a sufficient scale |
| [05 · Signed complex phase](#c05) | The imaginary form controls crossings, or the axial and transverse entries satisfy an exact energy match | A signed comparison can give all energies. The matched family has a uniform tail and two all-energy regimes. |
| [06 · Real phase and Fourier cuts](#c06) | A real fibre splits, and a phase derivative moves its whole kernel | All energies for exact signed families, or particular energies |
| [07 · Small principal remainder](#c07) | Smallness in a specified analytic norm or after exact flux factorization | All energies under a uniform estimate; stability on a compact window with a weaker bound |
| [08 · Matching an optical action](#c08) | A fast cell has a common action, string discriminant, or bounded primitive | All energies for prepared families; windows for finite-order matching |
| [09 · Several interacting scales](#c09) | Physical orbit averages, frequencies and analytic widths control the error across scales | All energies in the stated scale regime, with explicit obstructions when ratios are fixed |
| [10 · Short Fourier paths](#c10) | Few short frequency sums return near the relevant momenta, or their contributions cancel | Quantitative windows, sometimes quadratic in the carrier frequency |
| [11 · Certified phase gaps](#c11) | A full-fibre spectral gap can be bounded on each part of the target interval | A specified interval, its stability neighborhood, or all energies in conjunction with a tail |
| [12 · Transmission and reattachment](#c12) | Control of how the cross-face map transfers modes, or summable coupling of angular channels | Exclusion at each energy passing the boundary test, and all energies when it holds throughout |
| [13 · Coefficient variation](#c13) | An admissible parameter path with separated branches, or one adjustable diagonal entry | Generic all-energy exclusion and a growing window for every sufficiently large positive axial adjustment |
| [14 · Eigenspace tests](#c14) | Phase derivatives, a differential symmetry, nodal winding, or currents constrain every surviving state | Exclusion at a specified energy when the test succeeds; otherwise restrictions on a candidate |
| [15 · Spectral averages](#c15) | Heat, wave or spectral-measure information detects phase dependence | Dispersive energy intervals; a quantitative atom bound can decide a prescribed window |
| [16 · Spatial observation](#c16) | A mass lower bound or sufficiently few independent boundary data on large cells | Conditional exclusion, and bounded-window results in geometries with the required observation estimate |

[Common definitions](#setup) · [Combining the routes on two related tensors](#worked) · [Results from the supplied summary](#supplement) · [Complete class-ledger index](#index)

<a id="setup"></a>

## What the tests have in common

Let $A(x)=\sum_{g\in S}\widehat A(g)e^{2\pi i g\cdot x}$ on $\mathbb T^3=\mathbb R^3/\mathbb Z^3$, where $S\subset\mathbb Z^3$ is finite and $aI\le A(x)\le bI$ with $0<a\le b$. The physical operator is $L_A=-\nabla\cdot A\nabla$ on $\mathbb R^3$ in Lebesgue measure. Write $D=-i\nabla$. Its **Bloch fibre** $H_A(k)=(D+k)^{\mathsf T}A(D+k)$ acts on periodic functions. A real phase $k$ specifies the multiplier $e^{ik\cdot n}$ under translation by $n\in\mathbb Z^3$. Real phases are taken modulo $2\pi\mathbb Z^3$. With $p_n=2\pi n+k$, the $(m,n)$ entry of $H_A(k)$ is $p_m^{\mathsf T}\widehat A(m-n)p_n$. Thus a coefficient at $g$ couples $n$ to $n+g$ and the size of that coupling also depends on the momenta. At complex $k$ the same $k$ occurs on both sides with the indicated transpose.

An energy is **flat** if it is a fibre eigenvalue on an open set of real phases. Analytic Fredholm continuation then makes it a fibre eigenvalue at every phase, including complex phases. Conversely, at one fixed energy $E$, a single invertible $H_A(k)-E$ proves nonflatness. The phase can depend on $E$. Equivalently, a flat energy is an eigenvalue in whole-space $L^2(\mathbb R^3)$, or an atom of the density-of-states measure per cell. A fibre gap can lie inside the whole-space spectrum. Other phases may still have dispersing eigenvalues there. [Floquet background, Kuchment](https://arxiv.org/abs/1510.00971)

Four quantifiers recur. **All energies** means every $E\ge0$ for the same $A$. A **tail** means every $E\ge E_*(A)$. A **window** specifies an interval or a union of intervals for that $A$. A **generic** assertion specifies which parameter is allowed to vary and how large its exceptional set can be. Finding some dispersive intervals in every sufficiently high energy range has a weaker quantifier than a tail. In the formulas below $t$ denotes a chosen longitudinal coordinate and $y$ the other two coordinates. A *marking* is a choice of lattice coordinates for applying the argument. A weighted pencil $L_B(k)+V-E\rho$ has potential $V$ and positive mass density $\rho$. When the target is an ordinary-mass tensor, the proof must transform all three terms and the Bloch multipliers together.

<a id="c01"></a>

## 01. Start with the first periodic eigenvalue

**For every tensor in the problem**, $[0,4\pi^2a)$ contains no flat energy. At the periodic phase $k=0$, constants give the simple eigenvalue zero. On mean-zero functions the Poincaré inequality bounds the form below by $4\pi^2a$. This fibre therefore omits every energy strictly between these two levels. At $(\pi,\pi,\pi)$ the form is at least $3\pi^2a$, which also removes zero. More precisely, all real $k\notin2\pi\mathbb Z^3$ omit zero, and nonnegativity excludes every negative energy. The actual first positive periodic eigenvalue $\lambda_2(H_A(0))$ gives the open right endpoint for this argument.

To go further, retain the six modes $|n|^2=1$. On their span compute the smallest eigenvalue of the Gram form of $(A-aI)^{1/2}\nabla$. A strictly positive value raises the first periodic gap. Alternatively, use both $a$ and $b$ at several free shells. For example, the ledger obtains $[0,11\pi^2a)$ when $b/a\le2$. In a tensor with an invariant subspace, apply the low-energy argument only to its complement. In Class 211 the divergence-free mixed columns leave functions of the active coordinates invariant. The passive mean-zero sector costs at least the first transverse eigenvalue for the Schur complement of the active block, with the density and potential included. This transfers nonflatness of the active pencil up to that threshold. A half-cell trial and lower bound can give another window for strongly mixed entries (Class 540).

The explicit endpoint above uses the unit lattice, zero potential and unit mass. Large-scale unique continuation and wave dispersion give independent bottom-of-spectrum arguments. [Ledger remarks at lines 8151, 8267 and 8435](NO_FLAT_BAND_CLASSES.md#L8151) · [Armstrong–Kuusi–Smart](https://arxiv.org/abs/2005.01199) · [Duerinckx–Gloria](https://arxiv.org/abs/2304.14046)

<a id="c02"></a>

## 02. Reduce the tensor by an exact symmetry or change of coordinates

Look for a transformation which gives an operator with an already known phase witness. There are three especially short checks.

- **A missing Fourier direction.** If the nonzero support spans a space of dimension at most two, choose a primitive integral vector perpendicular to it. Fourier expansion in this invariant direction gives blocks with real longitudinal momentum $q=2\pi n+k_t$. At a fixed transverse phase their form is at least $c q^2$ for a positive constant depending on the lattice marking. Indeed, if $v$ is the primitive invariant vector and $q=p\cdot v$, then $a|p|^2\ge a q^2/|v|^2$. Hence at fixed $E$ the singular $q$ form a discrete set by analytic Fredholm theory. Choose $k_t$ outside their residues modulo $2\pi$. This proves all-energy exclusion at arbitrary contrast, with mixed entries allowed (Class 02).
- **A constant principal part in other coordinates.** For $A=f^2C$, $f>0$ smooth and $C$ constant positive, conjugating at fixed energy leaves a bounded scalar term. A complex phase makes the constant-coefficient inverse small enough to absorb it. Periodic coordinate changes, a closed shear and a finite covering can transport a result. In dimension three the ledger also recognizes conformal flattening by the Cotton tensor of $A^{-1}$ (Classes 01, 04, 12). A different recognition theorem starts with a continuous normalized Bloch eigenfamily of identical spatial density on an open three-dimensional phase ball. Class 577 then obtains an equivariant volume-preserving $F$ and constant $G$ with $DF\,A\,DF^{\mathsf T}=G$. Its entire spectrum follows explicitly.
- **A spatial symmetry.** For a lattice-compatible coordinate reflection $R$, check $A(Rx)=RA(x)R^{\mathsf T}$, allowing translation of the mirror. This includes the parity of the mixed entries. Reflection of the full operator yields all energies, including on the finite-cover moving frames of Class 11. A fractional translation combined with a rotation acts differently. A flat energy must occur in all $q$ cyclic sectors of Class 574. One missing sector at one phase removes that energy; multiplicities below $q$ at a single compatible fibre remove every energy. [Friedlander's reflection theorem](https://www.esi.ac.at/preprints/esi1037.pdf)

A further recognition test uses the harmonic coordinates $F=x+\chi$ satisfying $L_A F_i=0$ with periodic $\chi$. Put $G=DF\,A\,DF^{\mathsf T}$. If $G-\langle G\rangle=f(x)B$ for one fixed symmetric matrix $B$, the ledger derives an exact separation and all-energy exclusion. At fixed ellipticity and $C^{2,\gamma}$ bounds, a small defect in the corresponding second-corrector test gives a bounded window. [Corrector criterion, line 8167](NO_FLAT_BAND_CLASSES.md#L8167)

Full Fourier span in the given coordinates is compatible with a hidden reduction. Inspect the transformed density, lower terms, return after one cell and laboratory Fourier support. Rational shears and Möbius maps sometimes permit exact cancellation of denominators (Classes 97, 230, 244–245, 506–507). Adjusting other entries to realize that cancellation proves a construction for the resulting tensor.

**Two further geometric tests.** A trigonometric polynomial is real analytic. If $A$ equals a constant matrix $C$ on any nonempty open set, the identity theorem applied entry by entry gives $A=C$ throughout the torus. The fibre eigenvalues are then $(2\pi n+k)^{\mathsf T}C(2\pi n+k)$; at fixed energy a real phase can avoid the countable union of their level sets. For smooth coefficients, constancy on a patch supplies no such continuation.

For $g=A^{-1}$, a periodic metric conformal to $g$ with a **global nonzero parallel one-form** gives all-energy exclusion in the geometric result recorded in the supplement. Parallelism is taken for the conformal representative's Levi-Civita connection. The periods of the form can be irrational; joint spectral decomposition and choice of a complex phase handle this case. The conformal product with one marked Euclidean direction also has a published absolute-continuity theorem. A separate route uses a global circle action preserving both the quadratic form and the density: the conserved circle modes replace the ordinary Fourier modes along an invariant axis. In applying either test, check the global action on the period cell and its lift to the cover. [Project geometry results](research-log/RESULTS_RECORD.md#b5-exact-fixed-geometries-and-irrational-periodic-limiting-differentials) · [Krupchyk–Uhlmann, conformal product case](https://arxiv.org/abs/1312.2989)

<a id="c03"></a>

## 03. Separate transverse channels and follow their return

**Test the full transverse operators.** Fix a transverse phase. Find a common orthonormal basis for the transverse operators in the correct weighted space at the energy being tested. For exact separation the axial kinetic term, mixed terms, mass and return must also preserve the resulting channels after normalization. One may then write their longitudinal equations separately. In a scalar second-order equation the one-period transfer matrix has at most two Bloch multipliers. A countable collection of independent channels therefore forbids at most countably many multipliers. Choose another one. Finite blocks work with the corresponding finite-dimensional transfer matrix. This is why several unrelated longitudinal waveforms are harmless under *exact* separation (Classes 06, 69, 126, 128, 130). Commutation of the leading matrices pointwise is a weaker condition than a common eigenbasis for the differential operators.

For a moving transverse frame, follow it for one period. Verify that the return preserves the measure and the channel spaces, or satisfies the quantitative near-return estimate being invoked. Its eigenphases shift the forbidden multipliers. If a potential, flux or density couples channels, first bound the inverse in an appropriate weighted norm. The layered Riccati equation controls the logarithmic derivative of a nonvanishing channel solution; its centered primitive controls the conjugating weight. Integral variation, occupation discrepancy, bounded variation in longitude, a return-phase gap, or localized weak flux can provide the needed bound in different entries. No single longitudinal regularity hypothesis covers all these variants (Classes 05–10, 111, 115, 133–136, 486–505).

If there are finitely many **axial** rows left over, each still carries infinitely many transverse modes. One can sometimes finish them using marked two-dimensional phase escape: at fixed first real phase choose the other phase to omit $E$ (Class 89). The magnetic and matrix extensions require their stipulated common height coordinate, observably bounded first-order comparison, or triangular structure (91, 96, 101, 106–107, 110). An invariant four-mode sector alone gives a window only after the complement is bounded (544).

**A Liouville example with one common multiplier.** Let $x,y$ be the two transverse circle variables, $D_j=-i\partial_j$, and $w=f(x)+g(y)>0$. On $L^2(w\,dx\,dy)$ put
$$
P=w^{-1}(D_x^2+D_y^2),\qquad Q=w^{-1}\bigl(g(y)D_x^2-f(x)D_y^2\bigr).
$$
At zero transverse phase both are symmetric on smooth functions. The identity $Q=gP-D_y^2$, together with $[P,D_y^2]=[P,g]P$, gives $[P,Q]=0$. Diagonalize $Q$ on each finite-dimensional eigenspace of $P$. For smooth real coefficients making $D_t a(t)D_t+\alpha(t)P+\beta(t)Q$ uniformly elliptic, every joint mode gives a real scalar Sturm–Liouville equation at real $E$. Its one-period matrix $M$ in value and flux variables is real with determinant one. For $\zeta=i\exp(-1)$ one has $\operatorname{Re}\det(M-\zeta I)=1-\exp(-2)>0$. Hence this **same multiplier** omits every real energy in every channel. A periodic change of transverse coordinates can transport the density to a constant multiple of Lebesgue measure; for finite-Fourier examples check the resulting coefficients in physical coordinates.

<a id="c04"></a>

## 04. Avoid simultaneous resonances by choosing a transverse phase

**Keep the modes that can resonate. Choose one phase that avoids all of them at once.** For a stationary transverse operator $H_G(\beta)$ one useful quantitative condition is
$$
\lim_{\delta\downarrow0}\ \sup_E
\operatorname{meas}\{\beta:\operatorname{dist}(E,\sigma(H_G(\beta)))<\delta\}=0
$$
with normalized phase measure. This uniformity in $E$ is a substantive condition. Combined with axial crossing estimates it yields Class 37 at sufficiently strong transverse conductivity. Stationary or flat-reducible transverse geometry, averages along actual Fourier lines, and high-frequency transverse modulation give further ways to estimate the bad phases (Classes 38–46, 56, 59–62). For instance, one can keep all resonant couplings in a bounded set of axial rows, then count shifted transverse shells; deleting the couplings would change the sign estimate.

A second family uses a rational or irrational cyclic direction, meaning that an angular coordinate is absent from the reference geometry or enters through a linked shift. Keep the whole longitudinal profile on each resonant chain, including the scalar equation near a turning point. In the two-angle families, independent actions, complementary phase sets or upper band edges give a common phase even with stationary angular coupling. Signed slabs do a related job for $C+Bvv^{\mathsf T}$ with $C\ge0$, $\ker C=\mathbb R e$, $B>0$ and $v\cdot e\ne0$. Class 141 gives a tail when $C^{1/2}g\ne0$ for every nonzero Fourier shift of $B$. Its separate all-energy test bounds the reciprocal transverse displacement of strong shifts and the projected second Fourier moment of weak shifts (141–150). Classes 151–184 and 192–208 explain which drifts, rough multipliers and stiffness ratios preserve this count.

**Scope.** A uniform high-energy estimate gives a tail. A common low-mode gap, a compact-interval calculation, or a large product of stiffnesses can close the rest in the corresponding family. In Class 208 the product can be large with unrestricted ratio under its cyclic geometry and coupling hypotheses. In 235 the stationary angular quadratic form gives a tail at fixed scale; 236 also requires a separate compact-energy comparison for all energies. Classes 178 and 182 turn this into a coefficient test. Under their uniform bounds in the additive or cyclic geometry, it suffices that all nonstationary coefficients of the two multipliers $B,W$ vanish up to a finite length $K_0$. The compactness argument gives existence of $K_0$; the remaining modes can have arbitrarily high frequency. Weak convergence to a solved reference is used here together with compact-energy transfer and a uniform tail. Independent moving transverse principal entries can couple resonant wells at order $E$ and invalidate the shell count.

<a id="c05"></a>

## 05. Give the complex fibre a signed imaginary part

At a complex axial phase $k_t=\pi+i\tau$ let $S=\operatorname{sgn}(D_t+\pi)$ on the periodic cell. Look for a strictly signed imaginary pairing of $(H_A(k)-E)u$ with $Su$, or a nonnegative pairing whose nullspace is independently eliminated. A nonzero kernel vector would make the pairing zero. Split the modes by the sign of the axial momentum and charge the Fourier coefficients crossing the split to the available positive terms. Classes 30–34 and 48 give scalar or finite-row tests. Class 265 uses a simpler flux identity: a layered reference has a constant vector $w$ whose flux is $b(t)(0,u)$ for a fixed transverse vector $u$ and positive $b$; the phase choice and scalar conjugation then permit an arbitrary positive smooth scalar multiplier.

**An exact match can remove the dangerous energy term.** In a normalized pencil of the appropriate geometry suppose the offending terms are $-\tau^2 b-E\rho$, with $\rho=\rho_0-\gamma b$. Taking $\tau^2=\tau_0^2+\gamma E$ leaves $-\tau_0^2 b-E\rho_0$. The residual mass and the crossing terms must still satisfy the seed comparison. This is the common reason that matched subtractions, matched moving transverse blocks, and certain nonclosed mixed slopes can work at all energies (17–19, 66–68, 71, 118, 138–140, 166, 170, 176). In the geometry of 118, Class 140 even closes a nonnegative seed test by eliminating its possible kernel.

Two limits serve different purposes. Letting $|\tau|$ grow at each fixed $E$ can prove all energies. Choosing bounded imaginary height and sending $E$ to infinity gives a tail if the comparison is uniform there. The missing estimate for an independent principal perturbation is often visible in this pairing: its transverse derivatives can cost order $E$ near the shell. Class 72 quantifies the surviving window in one matched geometry for a perturbation bounded by $\delta$, namely $0\le E\le c(\delta^{-1}+\gamma\delta^{-2})$ for sufficiently small $\delta>0$.

<a id="matched-family"></a>

**A test directly on the entries of a matched tensor.** In a marking $x=(t,y)$, look for a fixed $e_*>0$ such that the mixed column is zero and the transverse block divided by $e_*+a(t,y)$ is independent of $t$, where $a=A_{tt}>0$. If this succeeds at the given tensor, its strength can be taken as $\varepsilon=1$. To vary the strength, fix a smooth positive definite $B(y)$ and write the family as
$$
A_\varepsilon=\operatorname{diag}\!\bigl(a(t,y),\,\varepsilon(e_*+a(t,y))B(y)\bigr),
\qquad r=\frac{a}{e_*+a},\qquad 0<r_-\le r\le r_+<1 .
$$
This is precisely $e_*(1-r)^{-1}\operatorname{diag}(r,\varepsilon B)$. Taking $a,B$ trigonometric makes the *physical* tensor finite Fourier, even when $r$ has an infinite Fourier series.

| Data held fixed | Energy conclusion reported in §4 of the supplement |
| --- | --- |
| Arbitrary allowed smooth $r,B,e_*$; $0<\varepsilon\le1$ | There is **one** threshold $E_*(r,B,e_*)$ above which every member has no flat energy. This includes the prescribed member $\varepsilon=1$. |
| The same profiles, sufficiently small positive $\varepsilon$ | **All energies** for every such $\varepsilon$. |
| $\varepsilon=1$, fixed $B,e_*$ and fixed axial profile $r_0(t)$ | **All energies** for $r$ sufficiently close to $r_0$ in $C^3$. |

To see the role of matching, set $E=e_*h^{-2}$, $k=(\pi+i/h,0,0)$ and $D=D_t+\pi$. Multiply the pencil on both sides by $\sqrt{(1-r)/e_*}$ and scale by $h^2$. The energy term is $-(1-r)$ and the imaginary shift squared contributes $-r$. Their sum is exactly $-1$, leaving the normalized pencil
$$
Q_h=h^2(\varepsilon L_y+DrD+W_\varepsilon)-1+ihJ,\qquad
L_y=-\nabla_y\cdot B(y)\nabla_y,\qquad J=rD+Dr=2r^{1/2}Dr^{1/2}.
$$
Here $W_\varepsilon$ is the real zeroth-order term from the multiplication. The antiperiodic axial derivative has a gap. Propagation along a transverse geodesic for a fixed time reduces the remaining comparison to $\partial_s+i\beta(s,t)\partial_t+\tfrac i2\partial_t\beta$ on a cylinder with $\beta>0$. Beltrami uniformization preserving axial antiperiodicity gives the lower bound used to obtain $\|Q_hu\|\ge ch\|u\|$. On the bounded energy range, weak transverse coupling allows one to freeze the slow variables and absorb localization errors. The real monodromy then omits $i\exp(-1)$ as in [03](#c03). Near $r_0(t)$, openness of the bounded-window gaps of the separated reference closes the same interval. For general $r$ and a fixed $\varepsilon$, the uniform tail leaves only finitely many candidate eigenvalues in any one real fibre below $E_*$. [Supplied result, §4](#supplement)

**What a symbol test detects.** Set $g=A^{-1}$, $\theta=b+d\varphi$ for a nontrivial closed one-form with periodic $\varphi$ and constant covector $b$, and use $|\xi|_g^2=\xi^{\mathsf T}A\xi$ for covectors. For scaled energy $e\ge0$ the symbol is $p_e=|\xi|_g^2-|\theta|_g^2-e+2i\langle\xi,\theta\rangle_g$. At $e=0$, one global sign of the Poisson bracket $\{\operatorname{Re}p_0,\operatorname{Im}p_0\}$ on the regular part of $p_0=0$ forces $\theta$ to be nowhere zero and parallel for $|\theta|_g^2g$. At $e>0$, assuming $\theta$ is nowhere zero, the corresponding conclusion in local orthogonal coordinates $dt=\theta$ is $\partial_t[(|\theta|_g^2+e)g_t]=0$ for the **tangential** metric $g_t$. The normal coefficient of the rescaled metric may still vary. This is why positive scaled energy admits matched families beyond the zero-energy product test.

A strict local bracket of the quasimode sign can instead yield normalized approximate solutions with residual $O(h^N)$ for every fixed $N$. Analytic layered examples in the supplied note have exponentially small singular values at large imaginary shifts even though they have no flat energy. An invertible periodic change of gauge preserves the exact kernel but can substantially alter the size of a singular value. [Project symbol calculation](research-log/attacks/round32-phase.md) · [Dencker–Sjöstrand–Zworski on semiclassical pseudospectra](https://arxiv.org/abs/math/0301242)

<a id="c06"></a>

## 06. Move a real phase across an exact Fourier cut

At a real fibre $k_0$ with eigenvalue $E$, let $P$ be the orthogonal projection onto its full eigenspace. If $P\,\partial_vH_A(k_0)\,P$ is invertible on that eigenspace for some real direction $v$, all branches through $E$ move away for sufficiently small nonzero phase displacement. This includes multiple eigenvalues and allows both signs of slope. Proving a signed inequality on an exactly invariant positive or negative Fourier half is one way to obtain this invertibility.

Here is a coefficient-level test to recognize the mechanism. Write the longitudinal, mixed and transverse entries as $a,b,G$. In the first-harmonic antiperiodic setting of Class 77, $G$ is stationary in $t$, $a,b$ have axial degree at most one, and the sole opposite-sign crossing vanishes if $-\pi^2a_1+i\pi\operatorname{div}_y b_1=0$ (subscript 1 denotes the axial Fourier coefficient). Verify also the increasing phase lift and signed derivative inequalities of that class. There is a finite way to find candidate markings of degree at most $m$ when the support has full rank: choose three independent integer shifts $g_j$, enumerate the possible integer triples $(g_j\cdot v)_{j=1}^3$ in $[-m,m]^3$, and retain the resulting primitive integer $v$ only if $|g\cdot v|\le m$ for every shift. With several exact cuts, preserve the kernel left by each preceding cut and choose a successful linear combination of compressed derivatives (Class 82). Periodic zero rows require their own removal. Sign-dependent weights, boundary-row estimates, matrix inequalities and reparametrizing a circle lift sharpen this same comparison (77–90, 93–109, 113–137, 516, 520, 524, 531–534).

For a stationary transverse block and closed mixed form, Class 35 proves all-energy exclusion for a positive axial first harmonic at arbitrary contrast. This removes the contrast restriction of the earlier Class 30 sign estimate **in that geometry**. Similarly the real Möbius radius $0.8407238$ in Class 532 is certified for a common reparametrization test. A sharp bound for this test or the closed-sign threshold in 534 locates the limit of that inequality. Beyond it the spectral question needs another argument.

<a id="c07"></a>

## 07. Absorb a principal perturbation into a controlled inverse

Choose a constant or layered reference for which the Bloch equation can be inverted with estimates. A perturbation of the **principal** matrix changes a second-order operator. Small amplitude is useful only in a norm which pays for the two derivatives on the resonant modes. For a constant $C>0$, Class 14 fixes a positive analytic strip width $w$ and bounds $\sum_g e^{w|g|_1}(1+|g|_1)^3\|\widehat B(g)\|$. In dimension three it obtains all energies for $C+\epsilon B$ with $|\epsilon|$ sufficiently small for that data. The proof divides using both the diagonal symbol and its shift difference and excludes resonant imaginary directions. A positive scalar factor or an analytic coordinate change can be removed first with the transformed lower terms retained (14–16, 20–22).

A layered reference allows a different check. Factor its differential equation in the longitudinal flux before estimating horizontal Fourier shifts. In Class 476 the longitudinal dependence of the reference can be bounded measurable. For the transverse perturbation coefficients $P_l(z)$ test the bound
$$
\sum_l e^{(r+C_*\tau)|l|}\operatorname*{ess\,sup}_z\|P_l(z)\|\le\epsilon_* .
$$
Here $r$ is the strip allowance, $\tau$ the longitudinal period in that marking, and $C_*,\epsilon_*$ the constants for its reference and ellipticity. The width pays for longitudinal propagation of a transverse shift. Related versions use a small optical primitive or a controlled change of angular coordinates (473, 475–476, 478–480, 482–484). Finite Fourier support makes this sum finite; its **size** decides the perturbation test. Fast sublattices or a delayed first return can make a larger physical perturbation small in the actual division (295–300, 346–354).

<a id="c08"></a>

## 08. Match the optical action of a fast cell

An **optical action** here is the phase accumulated over a period of the reduced one-dimensional characteristic equation. Having one common action lets modes share the leading propagation estimate. The ledger uses several distinct quantities to establish this; choose the one for the actual scale.

| Geometry of the cell | Quantity to check | What it buys |
| --- | --- | --- |
| Stretched layers with a weak transverse scale | Variation of the centered longitudinal primitive, and any unremoved mean mixed drift | A controlled inverse in stretched coordinates. An arbitrary optical mean gives only the deterministic window or generic conclusion stated in Class 28 unless stronger matching holds (23–29, 70, 75). |
| A rotating or matched angular matrix | The shell average in each direction, or at the fast Floquet scale the discriminant (trace of the one-period transfer matrix) of the actual scalar string | A comparison uniform in angle. Exact rotation or a sufficiently strong positive scalar matching term can give all energies with separate low/high overlap (73–76, 266–294). In Class 76, finitely many angular moments yield a growing energy window. In 400–404 finite temporal moments instead restrict the admissible carrier ratios, and the valid tensors can have all-energy exclusion. |
| A general fast axial cell with block entries $p,q,G$ | Put $\beta=q/p$ and $C=G/p-\beta\beta^{\mathsf T}$. In Class 305 the fast means of $\beta$ and of $\sqrt{\xi^{\mathsf T}C\xi}$, for all covectors $\xi$, are independent of slow angular position. Related classes straighten them simultaneously by a calibrated coordinate or phase change. | The remaining oscillation has a controlled primitive; small normalized errors can be absorbed throughout the spectrum in the specified carrier regime (301–320). |
| A transverse optical metric with trapped rays | Change the marked longitudinal direction and control its decaying solution, the transformed drift and the occupied range of the optical variable | A further all-energy construction with large trapped contrast and selected means (321–355). Prescribing the mean while choosing the other entries is an existence statement for a family. |

For a concrete scalar match, Class 285 takes $\operatorname{diag}(a(t,y),[c+a(t,y)\Gamma g(t)]C(y))$ with fixed positive smooth $a,C$, a smooth periodic $g$ between fixed positive bounds, small positive $c$ and large $\Gamma$. The same waveform that multiplies $a$ supplies the angular reserve. Class 291 permits independent waveforms under its own order of scale choices. A constant average of a matrix is generally insufficient even for the square-root action. Equality of that action does not imply equality of the full string discriminant. Hyperbolic or trapped trajectories obstruct some changes of coordinates. Strict concavity of the scalar-string Floquet exponent along a nonconstant affine family of positive waveforms obstructs some attempts at exact directional matching.

<a id="c09"></a>

## 09. Control interacting fast phases and their resonances

When there are several fast carriers, a formal average over independent angles can differ from the average along the orbit the physical coefficients actually follow. Write down the integer frequency vectors and their relations. At a resonance retain the resonant terms, or prove that their contribution is centered **on the physical orbit**. Next estimate the primitive of the remaining oscillations and the mixed terms introduced by the slow change of coordinates. The estimates must hold on the analytic strips used in the final inversion, including the bounds away from the resonant shell.

The long series from Classes 355–471 uses this test in four ways.

1. **Separated actions and winding (355–390).** Oblique translation, an invariant distribution of speed, or a common characteristic surface can preserve the longitudinal action through slow shape changes. For example, Class 371 fixes the weighted distribution of the positive fast coefficient over the fast coordinate, including its total mass. The action then stays the same although its pointwise profile changes. Check the mean drift produced by the moving coordinates as a separate condition.
2. **Finite moments and exact temporal actions (392–420).** If a remainder costs $N(dN)^{K+1}$, matching through finite order $K$ buys a sublinear range of the carrier $N$ in the small ratio $d$. At a fixed positive $dN$ this estimate grows with $N$. A traveling waveform, an exact orbit average, or compatible relations among time harmonics can replace the finite Taylor estimate.
3. **Approximate laws and small divisors (421–446).** Bound the discrepancy of the longitudinal and temporal actions against the available inverse margin. Small denominators may be acceptable for a particular waveform if its Fourier coefficients divided by the corresponding divisors remain summable on the needed strip. A gauge which straightens slow time can enlarge a fast angular shift; include that cost.
4. **Curvature and independent scales (447–471).** Mixed terms can cancel the drift left by the slow coordinates. Otherwise control its curvature directly, strengthen transverse diffusion where allowed, or change the order in which the longitudinal and temporal equations are solved. Independent and exactly commensurate frequencies have different error bounds.

In the entries that deliver all energies, the proof first chooses profiles, carrier ratios and margins as specified, then fixes a sufficiently large admissible carrier. That *one* resulting tensor works at every energy. A theorem saying that one can choose a larger carrier for each desired energy bound has the window quantifier instead. The interspersed $A_\eta$ interval certificates are applications of [11](#c11), independent of these changes of scale.

<a id="c10"></a>

## 10. Use short Fourier paths to prove a growing energy window

At fixed energy the important Fourier modes have momenta of size comparable to $\sqrt E$. A shift may be individually large and return to this region after only two or three steps. Include both signs of every frequency and enumerate **sums** of shifts. When short returns are separated, lie in a common lower-dimensional subspace, or cancel in the actual matrix elements, the complementary modes can be eliminated with a controlled error.

A useful test with no small-contrast hypothesis is Class 549. In physical units let $S\subset2\pi\mathbb Z^3$ be the nonzero Fourier frequencies and let $\Gamma_J$ be all sums of at most $J$ elements. Suppose every nonzero element of $\Gamma_J$ has length at least $M$. For $0<\varepsilon<1$, $M$ sufficiently large and $J\ge C(a,b,\varepsilon)\log(2+M)$, each $0\le E\le(1-\varepsilon)aM^2$ is omitted on a set of real phases of normalized measure at least one half. Class 552 allows low short returns when their real span has dimension at most two, with its additional length condition. This can work when the *entire* reciprocal group has rank three, outside Class 02.

Two extensions use coefficient values. **Fast axial homogenization** keeps the actual harmonic mean and the first terms of the eliminated operator. Successive cancellations produce examples with window sizes of orders $M$, $M^{4/3}$, $M^{3/2}$ and higher subquadratic powers; exact mass, mixed and angular matching can give $cM^2$ (232–264, with separate all-energy entries). **Oblique modulation** already gives $[0,c_A P]$ for every fixed positive trigonometric profile $A_P(t,y)=\mathcal A(t+P y_1,y)$ at sufficiently large integer $P$ (559). A closed effective mixed form, separation of the resonant harmonics, or vanishing low density corrections improves this, up to quadratic windows in identified families (547–571). Test each slow mode at its own resonance when possible. In each formula $M$ or $P$ changes the tensor. A large power of that parameter does not supply a tail for a prescribed member.

<a id="c11"></a>

## 11. Certify a gap of the full fibre and join the intervals

**Use two bounds on the same infinite-dimensional fibre.** At a real phase choose a target interval $[L,U]$. Exhibit $m$ independent trial vectors with Rayleigh quotients strictly below $L$ on their entire span. At $U$ bound the full form below by a comparison with at most $m$ nonpositive directions. The omitted Fourier modes must have a proved positive lower bound. By min–max the entire closed interval misses this fibre. A positive-square decomposition permits dropping entire nonnegative squares for the lower bound and retaining the true form on the trial space (53, 55). Directed rounding or exact arithmetic must preserve both strict inequalities. Adjacent intervals can use different phases.

At complex phase replace the real count by a lower bound on the smallest singular value of the **exact** finite Schur complement (the operator after solving for all exterior modes). Control the difference between this operator and the matrix used in the calculation, including outgoing and returning couplings (63–64). At real phase Class 576 supplies a finite residual test using every outgoing Fourier row. It eventually certifies any strictly omitted energy; the required size depends on the data. This distinction matters when an eigenvalue of a truncated matrix hardly moves with phase. A related converse in the remark at line 1020 counts *generic* tuples of phases for a prescribed support: exact singularity on a qualified tuple forces persistence. An arbitrary numerical panel has no such positive-flatness guarantee.

**How to combine and transfer certificates.** A compact target can be covered by finitely many strict phase gaps if every energy has a witness. A genuine high-energy theorem for the same coefficient can finish an all-energy proof when the ranges meet. For a relative form perturbation $(1-\rho)A\le A'\le(1+\rho)A$, min–max turns a positive certified gap $[L,U]$ with strict endpoint margins into $[(1+\rho)L,(1-\rho)U]$ if the interval remains ordered. Recheck adjoining intervals after shrinking. This explains both the long benchmark sequence and why each numerical result carries its own coefficient and energy bounds. See the [worked example](#worked).

<a id="c12"></a>

## 12. Glue two faces of a cell or reattach coupled channels

Cut a period cell across its longitudinal direction. At fixed $E$ and transverse phase relate boundary values to their outward conormal derivatives (the fluxes). Gluing with nonzero Bloch multiplier $r$ leads in the indicated normalization to $D+rC+r^{-1}C^*$, where $C$ transfers data between the two faces and $D$ contains the same-face terms. Include the finite interior eigenspace if $E$ is a Dirichlet pole. A multiplier for which the augmented matching problem is injective excludes $E$.

- **Reflection and local collar changes.** A reflected reference gives a compact self-adjoint cross map, injective by Cauchy uniqueness. Moving $r$ along an imaginary ray controls its resolvent. To alter one or both ends, compare the changed cross map relative to that reference in the same trace norm, paying the difference of optical actions in both directions. Anisotropy and weak derivative terms require the appropriate conormal derivative. This permits some reflection-breaking examples (515, 521–530, 536). An arbitrary trigonometric perturbation cannot be supported strictly inside a collar; check the literal finite-Fourier realization separately.
- **Separated channels with summable interchannel coupling.** A diagonal reference may lack a common safe ray for its infinitely many multipliers. Average the Green operator, between the actual coupling factors, over a complex annulus. For example, 508 assumes trace-class diagonal and reverse corrections, a forward correction $C_0B$ with $B$ trace class, and injectivity of the full forward cross map, in its specified separated reference. Trace class means that the singular values are summable. Block dimensions, angular smoothing and the trace-ideal bounds determine which noncommuting variants work (510–512, 514, 517). An abstract block pencil needs a local conductivity realization to enter the original tensor class.

Positivity of individual scalar propagation factors does not force their coupled product to have real period multipliers. A small unweighted coupling can dominate an exponentially small cross map. Operator sign, relative size or a genuine angular-resolvent estimate is the extra hypothesis here.

<a id="cross-face"></a>

**Boundary information available for an arbitrary smooth tensor.** Fix $E$ and a transverse character. A thin oblique integral cell can avoid Dirichlet resonance, or one can use a complex Robin boundary condition. In the corresponding trace norms, let $s_j(C)$ denote the singular values of the normalized cross-face map, in decreasing order. The two-dimensional face gives
$$
c_1\exp(-C_1\sqrt j)\ \le\ s_j(C)\ \le\ C_2\exp(-c_2\sqrt j).
$$
The constants depend on the cell, coefficients and fixed spectral data. The upper bound estimates contraction of the $j$-dimensional volume of boundary traces propagated between slices; the lower bound uses boundary frequency and interior Cauchy stability. [Project upper estimate](research-log/attacks/round5-cauchy.md) · [Project two-sided estimates](research-log/attacks/round13-boundary.md) · [Alessandrini et al., Cauchy stability](https://arxiv.org/abs/0907.2882)

To use the estimate, normalize by the two collars and write
$$
F(\zeta)=I+K_L+K_R+\zeta C+\zeta^{-1}C^*,\quad
D_L=(I+r|C^*|)^{-1/2},\quad D_R=(I+r|C|)^{-1/2},\quad r=|\zeta|.
$$
Here $K_L,K_R$ are the same-face corrections and $|C|=(C^*C)^{1/2}$. The directional bounds for some $\alpha>0$ are $\|K_R f\|\lesssim\|Cf\|^\alpha\|f\|^{1-\alpha}$ and $\|K_L f\|\lesssim\|C^*f\|^\alpha\|f\|^{1-\alpha}$. They give
$$
D_LF(\zeta)D_R=D_L(I+\zeta C)D_R+O(r^{-\gamma}),\qquad \gamma>0 .
$$
Flatness forces the lower norm $\inf_{\|u\|=1}\|D_L(I+\zeta C)D_Ru\|$ to be $O(r^{-\gamma})$ at every large multiplier. One lower bound exceeding the actual error at one multiplier supplies the missing witness. The singular values of $C$ give sizes, while this test also depends on how $C$ maps one boundary mode into another.

| Additional information at the chosen energy | How it helps select a multiplier |
| --- | --- |
| The essential spectrum of the unitary polar factor of $C$ lies in an open semicircle | Rotate $\zeta$ onto a ray on which a positivity estimate applies. Even constant shear can give a full circle of polar phases. |
| The normalized $C$ is boundedly similar to a normal operator, with the admitted relative errors | Choose both $\log r$ and the argument to avoid the critical modes. For the nonnormal block version with exponentially small collar remainders, block sizes $m_j$, norms $\rho_j\to0$ and condition numbers $\kappa_j$ satisfying $m_j(1+\log\kappa_j)=o(\log(1/\rho_j))$ permit the balanced inverse estimate. |
| One has the relative representation $C=(\operatorname{Op}(m)+K)\exp(-h(D))$ with the control of the model | Here $m$ is the leading multiplier symbol, $K$ the allowed relative remainder and $h(D)$ the tangential attenuation. In one tangential dimension zero winding allows elimination by a complex-shift equation on the two Hardy spaces. In two dimensions group the Fourier terms of $\log m$ by primitive lattice direction; a ray avoided by all surviving resonant phases suffices. This representation is an extra hypothesis. |
| Only a union of resonant tangential lines has been isolated | At $R=\log r$, let $\Delta$ bound the difference between each line's minimum attenuation and $R$. A common argument gives the **compressed** inverse bound $\exp(C\sqrt R(1+\Delta)^{5/2})$. To exclude $E$ one must still bound the complementary modes and their coupling back into the lines. |

Two abstract examples show why relative control matters. A bilateral weighted shift can have dense range, be injective along with its adjoint, have the stated decay of singular values, and give a pencil singular for *every* $\zeta\ne0$, even with directional collar bounds. A positive diagonal compact $D$ also admits a rank-one change $C=D+uv^*$ for which $C,C^*$ are injective and $I+\zeta C+\zeta^{-1}C^*$ always has a kernel; $s_j(D)$ can be of order $\exp(-c\sqrt j)$. These are counterexamples for abstract boundary operators. Applying them to a conductivity would require realizing their mode coupling by an actual period cell. The rank-one change here acts on boundary data; Cluster 13 varies a physical coefficient of $A$. [Normalized normal-similarity criterion](research-log/attacks/round6-boundary.md) · [Supplied results, §§7–8](#supplement)

<a id="c13"></a>

## 13. Separate spectra by varying a coefficient

**If one entry can change**, Class 196 applies even when every nonconstant Fourier coefficient is fixed. Put $A_s=A+s e_t e_t^{\mathsf T}$ on its open interval of ellipticity. At phases $0$ and $\pi e_t$, the spectra are disjoint for all but countably many $s$. Only finitely many collision parameters occur on a compact parameter interval in a bounded energy window. Thus almost every $s$ gives all energies for that same $A_s$. The reason the one-entry theorem is powerful is that the limits of the rescaled analytic eigenvalues $\lambda(s)/s$ as $s\to\infty$ at the two phases belong to disjoint sets of squared periodic and antiperiodic momenta. No two opposing branches can therefore agree identically.

The common argument is to find a path and phases on which persistent coincidence of analytic branches is impossible. A path to a constant tensor works in a finite Fourier space with fixed mean (13). A path through a tensor with all-energy exclusion can use two phases with disjoint spectra (102). Several limiting phases can also have empty *joint* spectrum when all pairs meet (201). In a finite-dimensional admissible Fourier space with free constant entry, integration along the Class 196 lines gives full Lebesgue measure. Openness of the no-flat condition on each compact energy window and density from those lines give a residual no-flat set as well. In a fixed-mean Fourier space, use the anchored lines of Class 13 inside that space for the same generic conclusion. Preserve the specified parameter space. In particular Class 196 changes the mean; Class 13 also treats spaces where the mean is fixed. Allowed local scalar, density, single-entry, determinant-preserving and isospectral-matrix variations have their own admissibility conditions (180–219). Here *residual* means containing a countable intersection of open dense sets.

Class 575 separates a specified phase pair on a bounded window by a suitably chosen finite Fourier perturbation, which may require new frequencies. Classes 116, 120 and 204 give effective or computability refinements in their respective families; a computable transcendental amplitude chosen by their construction is different from an arbitrary prescribed algebraic amplitude. Class 545 gives an averaged count in the axial scale for small high-energy windows. None of these quantifiers decides an individual exceptional parameter. A compact finite-dimensional coefficient box also admits the quantitative distance-to-exceptional-set bound of the remark at line 39333.

<a id="rank-one-window"></a>

**A deterministic window for every large positive adjustment.** For the unweighted acoustic operator of the supplement, put $P=e_1e_1^{\mathsf T}$. There are $c_A>0$ and $s_A>1$ such that **each** $s\ge s_A$ excludes all flat energies in $[0,c_A s(\log s)^2]$. The generic theorem above gives every energy for almost every $s$; the window also covers the possible exceptional large parameters. To see the energy scale, choose $a_0>0$ with $A-a_0P>0$ uniformly and set $\delta=a_0/(s+a_0)$. Then $\delta(A+sP)=a_0P+\delta(A-a_0P)$, so a physical energy $E$ corresponds to $\delta E$ for the normalized tensor. Freezing leaves a one-dimensional inverse with growth at most $\exp(C\sqrt{1+\delta E})$ and mixed terms of order $\sqrt\delta$ in the scaled transverse derivative. Taking $\delta E$ up to a small multiple of $\log^2(1/\delta)$ gives the window. Along this normalized path the positive perturbation makes each analytic periodic eigenbranch nondecreasing. The fixed-complex-fibre argument in §5 uses this and analytic Fredholm continuation to give another proof of the countable-exception conclusion. The value $s=0$ still requires a witness for the given $A$. [Supplied result, §5](#supplement)

**Combining the uniform tail with parameter variation.** For fixed $a,B,e_*$ in the [matched family](#matched-family), only finitely many $\varepsilon\in(0,1]$ can have **any** flat energy. This follows by combining the supplement's two bounds with the analytic-branch argument.

Choose $\varepsilon_0>0$ in the regime where every $0<\varepsilon\le\varepsilon_0$ is already covered at all energies. At $\varepsilon_0$, fix one real phase and then choose a second that omits every energy in the first fibre's spectrum. Such a choice exists because that spectrum is countable and each of its nonflat energies occurs on a real phase set of measure zero. For $\varepsilon\ge\varepsilon_0$ a collision relevant to flatness must lie at or below the uniform threshold $E_*$. At each of the two fixed phases, analytic eigenbranches are nondecreasing since the transverse form increases with $\varepsilon$. Only finitely many branches start at or below $E_*$ at $\varepsilon_0$. The differences of those finitely many branch pairs are nonzero at $\varepsilon_0$ and analytic on the ellipticity interval, which extends past $1$. They have only finitely many zeros on $[\varepsilon_0,1]$. The same finiteness holds on $(0,R]$ for each finite $R>0$, by applying the argument with $RB$ and parameter $\varepsilon/R$. A particular coupling, such as $1$, can still require an individual test.

<a id="c14"></a>

## 14. Rule out a persistent eigenspace at a specified energy

Fix a real phase and take an exact eigenvalue $E$ of that fibre. Study the **entire kernel** as the phase varies. For a simple state, a nonzero phase derivative, a nonzero integrated Bloch current, or a nonvanishing directional second derivative suffices. One geometrical test (189) takes a real sign phase, a simple eigenvalue of index $n$, and $m$ nodal domains of a real eigenfunction. Let $W$ consist of real covectors annihilating the lattice windings of loops in those domains. If $\dim W>n-m$, a negative Hessian direction rules out flatness at $E$. At a multiple eigenvalue, $W\ne\{0\}$ also suffices when $m$ equals the top index of the cluster. Classes 212 and 221 use phase periods on the complement of the zeros or a common phase for a multiple eigenspace. A moving member of a multiple eigenspace can coexist with another state of constant energy.

At a crossing compress derivatives to the true kernel as in [06](#c06). If the first derivative is singular, the next effective derivative includes propagation through the complementary resolvent. At a phase of minimum nullity, full persistence forces the entire local reduced matrix on that kernel to vanish identically. A nonzero entry of a higher derivative can reduce the nullity; complete the reduction before claiming an omitted phase. For a candidate direction $e$ of plane waves with constant amplitude, test $g^{\mathsf T}\widehat A(g)e=0$ and $e^{\mathsf T}\widehat A(g)e=0$ for all $g\ne0$. These say that the linear flux divergence and the variable part of the quadratic coefficient both vanish. The known plane waves must then be removed **exactly** in the compact tests of 223 and 228. Intersections of their candidate lists can survive both probes at the same arithmetic energy.

There is also an exact **symmetry** test. Class 539 uses two periodic differential operators which preserve the $E$-equation and commute on its solutions. At one point the three principal symbols (including that of $L_A$) must have no common nonzero complex covector. Each fixed pair of joint eigenvalues then allows only finitely many independent joint solutions. A flat family on an open ball of three complex phases would force infinitely many characters at one such pair, a contradiction. Class 541 counts axial characters at one fixed transverse phase instead. It uses one symmetry whose action on Cauchy data has the required countable, finite-multiplicity boundary spectrum. This proves an exclusion at each energy satisfying the hypotheses. Fourier propagation to arbitrarily large momentum, mass in every diagonal slab, sharp axial kinetic lower bounds, different curvature responses, or failure of a common reducing subspace constrain the possible kernel. Alone they still allow a phase-dependent family of eigenvectors. The detailed remarks after Class 577 record these distinctions for the literal benchmark.

<a id="current-average"></a>

**A time-averaged current test for general coefficients.** At a hypothetical flat energy $E>0$ set $h=E^{-1/2}$ and $P_h=h^2H_A(k)$. At a real phase of locally constant flat multiplicity let $\Pi_h$ project onto the eigenvalue $1$. Differentiating $P_h\Pi_h=\Pi_h$ and compressing gives $\Pi_h J_j\Pi_h=0$ for each $J_j=h^{-1}\partial_{k_j}P_h$. Let $\delta_h$ be the distance from $1$ to the rest of this fibre's spectrum. Average the spectrally localized current under the evolution generated by $P_h/h$ over $[0,T]$, and denote the result by $\overline J_{j,T}$. For a unit vector $u$ in the range of $\Pi_h$, spectral decomposition on its orthogonal complement gives
$$
\sum_j\|\overline J_{j,T}u\|^2\ \le\ C\left(\frac{h}{T\delta_h}\right)^2 .
$$

The classical observable is displacement on the lifted geodesic trajectory divided by $T$. A contradiction would follow if the quantum expectation of its squared norm were at least $m_h>0$, the comparison error were $o(m_h)$, and $(h/(T\delta_h))^2=o(m_h)$. The **actual** fibre gap occurs here. If it were of order $h^3$ (the three-dimensional mean spacing at the scaled energy) and $m_h$ were bounded below, this approach would need $T\gg h^{-2}$. Some closed lifted trajectories have zero net displacement. Both the displacement estimate on the states in question and the propagation estimate over the required time are substantive hypotheses. Logarithmic-time results for eigenfunction expectations on compact hyperbolic surfaces illustrate the distinction. In the [matched family](#matched-family), the cancellation supplies a different, fixed-time argument. [Supplied result, §3](#supplement) · [Han, propagation on hyperbolic surfaces](https://arxiv.org/abs/2611.04131)

<a id="c15"></a>

## 15. Detect dispersion or exclude an atom by spectral averages

There are two ways to use spectral averages, with different outputs.

- **Show that some energy intervals disperse.** Compare heat or wave propagation at two phases. A path winding around the torus has a different character at the two phases. Class 573 proves for every smooth elliptic tensor and fixed $\varepsilon>0$ that every sufficiently large $[X,X^{1+\varepsilon}]$ contains an open interval of actual spectral energies omitted by the periodic fibre. Its length is at least $c E_*^{-3/2}$ for some $E_*$ in that interval. Clean shortest winding paths give stronger phase motion under the geometric hypotheses of 572; opposite velocities may occur at different energies. The conclusions leave other high energies undecided.
- **Rule out a flat atom in a specified window.** For the normalized density-of-states measure per primitive cell, a flat energy has mass at least one. A certified upper bound below one for the mass of an interval excludes flatness there. A more selective finite-Fourier test averages the spectral measures of finitely many launch modes over a phase segment whose full line is dense modulo the reciprocal lattice. On a chosen compact interval $I$ their combined measure $\nu$ has an atom of mass at least a known $\beta>0$ at every flat energy, and any atom in $I$ implies flatness. Compute $C_j(s)=\inf\{\int|p|^2\,d\nu:\deg p\le j,\ p(s)=1\}$ from finite Fourier moments. A single $j$ with $C_j(s)<\beta$ throughout $I$ is necessary and sufficient for exclusion on $I$ in the ledger's test. The argument establishes existence of such a finite $j$ on a successful window without giving an a priori degree. [Moment test, lines 40019–40037](NO_FLAT_BAND_CLASSES.md#L40019)

The first argument needs only a detectable difference between spectra. The second bounds the mass of a possible *stationary* contribution. This explains why observing dispersive branches, even at arbitrarily high energies for the same tensor, does not settle the all-energy conjecture.

<a id="c16"></a>

## 16. Use spatial decay or count boundary observations

**Use what full flatness would force in physical space.** A flat energy gives a whole-space $L^2$ eigenfunction. Under the smooth periodic hypotheses the ledger constructs a representative with cellwise $H^1$ norm bounded by $C e^{-c|n|^{3/2}}$. A lower bound on distant annular mass that decays more slowly for every such nonzero solution would contradict it. At the same exponent the constants matter. Qualitative unique continuation only rules out exact vanishing on an open set. The positive-energy harmonic lift also contributes a factor growing as $e^{\sqrt E\,R}$ over distance $R$. [Ledger's comparison of decay rates](NO_FLAT_BAND_CLASSES.md#L35421) · [Armstrong–Kuusi–Smart](https://arxiv.org/abs/2005.01199)

A second version uses a supercell of side $N$. A band flat in all three phase variables supplies at least $N^3$ independent states at its energy on that cell by folding the phases. Even one twist and one $N$ having a smaller eigenspace excludes that energy. If a measurement is injective on these states and takes only $o(N^3)$ independent values, it excludes the flat energy. Class 543 implements a finite tangential-frequency observation of the value **and** conormal on a cut in its reflected geometry, with stability on a compact window. For unequal halves or several cuts, check the precise sector, trace kernel and dimension bound. Another sufficient test at a fixed transverse phase is sublinear growth along a sequence of slab lengths $L$ of the strict Neumann count below $E$ minus the inclusive Dirichlet count through $E$. The endpoint conventions matter at a candidate flat energy.

**Counterexample checks belong here too.** A phase plane of stationary energies, exponentially small signals at finitely many samples, or a zero-width band achieved only when ellipticity is lost can satisfy a weaker problem. In the mixed near-degenerate example at line 36374 the isolated flat level occurs at the degenerate limit; small positive ellipticity produces narrow bands and leaves exact flatness to be tested. The ledger also discusses rough conductivities, operators on cylinders, and ideal inclusions with different domains. Their relevant spatial, reflection and parameter tests are indexed at lines 1679 and 10266. For a compactness construction one needs a limit at a positive ellipticity floor and an exact flat energy persisting on a dense set of phases.

**Axial persistence and a twisted example.** At one fixed transverse phase, persistence for every axial character already forces a nonzero solution on the axial cylinder with cell norms bounded by $C\exp(-c|n|^{3/2})$ along its length. This uses the cross-face transmission upper estimate and a Fredholm construction. It puts the continuation problem on a cylinder under a weaker flatness assumption than full three-dimensional persistence. A lower bound on the tail of each nonzero solution that is incompatible in rate or constant with this upper bound would close this route. A different route would establish enough relative control on mode transfer to select a multiplier directly in [12](#cross-face). [Project localization argument](research-log/attacks/round5-cauchy.md#4-quantitative-localization-if-the-pencil-is-everywhere-singular)

The choice of deck transformations matters. On $\mathbb R_t\times\mathbb T^2_y$ the metric $dt^2+(dy_1+t\,dy_2)^2+dy_2^2$ is preserved by $(t,y_1,y_2)\mapsto(t+1,y_1-y_2,y_2)$. On the transverse mode $\exp(2\pi i(y_1+n y_2))$ its positive Laplacian becomes $-\partial_t^2+4\pi^2+4\pi^2(t-n)^2$. All the translated oscillator ground states have energy $4\pi^2+2\pi$. The deck map permutes their integer labels, so a Bloch sum of them realizes this exact energy for every axial character. This is genuine flatness for a scalar operator with **sheared gluing**. The original problem prescribes ordinary lattice translations; the shear changes the operator class. [Supplied example, §8](#supplement) · [Andriot–Tsimpis, Heisenberg nilmanifold spectrum](https://arxiv.org/abs/1806.05156)

<a id="worked"></a>

## How the routes fit together on a prescribed tensor

Start with $A_\#=\operatorname{diag}(\alpha_\#,I_2)$, using the *specific* axial trigonometric polynomial in Class 49, and take
$$
 A_\eta=\operatorname{diag}\bigl(\alpha_\#,\,1+\eta\cos(2\pi t),\,1-\eta\cos(2\pi t)\bigr),\qquad |\eta|<1.
$$
These two tensors share the axial coefficient. The change puts a moving matrix directly on the transverse derivatives. Its contribution can grow with transverse momentum, precisely where the signed axial comparison for $A_\#$ has a small margin.

| Data held fixed | What the ledger proves | How the routes fit |
| --- | --- | --- |
| $\eta=0$ (the original Class 49 tensor) | **Every energy**, Class 65 and the independent paper proof at line 4964 | A sign and shell argument gives a tail. Full-fibre certificates cover the lower and intermediate intervals and meet that tail. In the Class 65 normalization $e=E/(4\pi^2)$, coverage reaches $12641.02$ and the tail starts at $12593$. |
| $\eta$ allowed to vary in $(-1,1)$ | **For all but countably many amplitudes, every energy**, Class 102 | The solved member at zero anchors analytic continuation in the coefficient. In a compact amplitude interval only finitely many parameters can be exceptional on a bounded energy window. |
| $\eta=1/10$ fixed, $e=E/\pi^2$ | **The connected closed interval** $0\le e\le 88.80+12705/583680000$, plus separate higher intervals | The successive real-fibre counts use the same tensor and may switch phase from one interval to the next. There are additional panels near $e=98,128,162,200,242$ and the closed panel $[287.9900395,288.0099494]$. The gaps between these results and an all-energy proof remain open in the ledger. |
| $(1-\rho)A_{1/10}\le A'\le(1+\rho)A_{1/10}$, $\rho\le23105/98618582893$ | **The closed interval** $82.80\le E/\pi^2\le88.80$ | The last 21 certified gaps still overlap after min–max shrinkage. The weakest join is at $84.48$. The stated radius is optimal for these enclosures under this transfer argument. |
| $\eta=1/10$ fixed at general high energy | Some dispersive intervals and necessary conditions on possible stationary states | Wave/heat comparisons, Fourier propagation, neutral rays, turning estimates and kernel derivatives constrain different aspects of the problem. An all-energy proof still needs to eliminate the residual kernel at each candidate energy. |

For other amplitudes, consult the source entries for their exact ranges. For example, the remark at line 33984 includes $[0,18.20004\pi^2]$ for every $|\eta|<1$, while Class 527 includes $[0,29.20\pi^2]$ on $[.9899,.9901]$. Comparing endpoints requires keeping the amplitude interval and the energy normalization fixed. [Class ledger](NO_FLAT_BAND_CLASSES.md) · [Last certificate and stability calculation](NO_FLAT_BAND_CLASSES.md#L40269)

<a id="supplement"></a>

## Where the supplied results enter the guide

The supplied Chinese research summary (local source note) treats smooth tensors; its positive results also apply to members of those families with finite Fourier support. Its eight sections are integrated under the proof ideas they use. The matched-family finite-exception conclusion in Cluster 13 is a deduction combining the two sources. The boundary models and the twisted example have their own operator domains.

| Source section and lines | What to look for in this guide |
| --- | --- |
| Overview, 1–14 | [Physical operator and types of conclusion](#setup) |
| §1, 15–28 | [Flatness and the bottom interval](#c01), [atoms](#c15), [supercell multiplicity](#c16) |
| §2, 29–50 | [Analytic constancy, reflection, global parallel form and circle symmetry](#c02); [Liouville separation](#c03) |
| §3, 51–69 | [Projected currents and the time scale needed for a displacement test](#current-average) |
| §4, 70–110 | [Matched coefficients, uniform high-energy tail, and two all-energy regimes](#matched-family) |
| §5, 111–123 | [Rank-one coefficient change, countable exceptions, deterministic large-parameter window](#rank-one-window) |
| §6, 124–136 | [Bracket rigidity at zero and positive scaled energy, and quasimodes](#c05) |
| §7, 137–176 | [Transmission estimates and sufficient conditions on the cross-face map](#cross-face); [axial localization](#c16) |
| §8, 177–183 | [Abstract counterexamples to size-only transmission tests](#cross-face); [exact flatness for twisted gluing and the remaining PDE questions](#c16) |

<a id="index"></a>

## Source coverage and lookup

This index covers **40,324 physical lines** of the [source ledger](NO_FLAT_BAND_CLASSES.md), from its opening definition through the last stability calculation. It includes **577 numbered classes and 159 separately headed remarks**. The line ranges form one consecutive partition. Each row includes its proof, internal remarks, examples, displayed calculations, tables, code and blank lines up to the next heading. A cluster number leads back to the explanation above. The first number names the main route; additional numbers flag another route used in the entry. **Overview** marks a remark that compares several routes. The title and line numbers also work as search keys in editors that open the ledger at its beginning.

The numbered index below refers to the class ledger. The [separate source map](#supplement) traces the additional results to the supplied summary. The finite certificates are indexed with the arguments that justify their use; reorganizing them did not involve replaying each numerical verifier. For applying a theorem, retain the regularity, marking, parameter order and norm bounds in its source entry. The scope statement attached to an individual result takes precedence over the ledger's early introductory description of the collection.

### Results inside remarks that are easy to overlook

| Source lines | What to look for | Route |
| --- | --- | --- |
| 1020–1164 and 1683–1767 | Finite generic phase tuples that test exact flatness; narrow positive bands, seam and twist obstructions, almost coincident branches, and small complex residuals | [11](#c11), [14](#c14), [16](#c16) |
| 6387–6471, 7180–7288, 8514–8616 and 8858 onward | Technique inventory; avoiding Dirichlet poles by choosing a seam; obstacles to a trace argument, and the fast-decay and supercell alternatives | [05](#c05), [06](#c06), [11](#c11), [12](#c12), [16](#c16) |
| 8151–8166, 8267 onward and 8435 onward | Universal low interval, first-shell Gram test, contrast-dependent higher-shell intervals | [01](#c01) |
| 10266–10276 | Imported summary on measurable Stäckel coefficients, general low/high partial results and ideal inclusions. The stated reflection and generic dilation results for holes and perfect conductors use a different operator domain | [01](#c01), [02](#c02), [03](#c03), [13](#c13), [15](#c15), [16](#c16) |
| 28785 onward and 35319–35473 | How to differentiate the exact Schur complement, the limits of large imaginary phases, marked planar and boundary alternatives, and comparing limiting density-of-states measures at the coefficient-error scale | [04](#c04), [06](#c06), [11](#c11), [12](#c12), [15](#c15) |
| 30486 onward, 31110 onward, 33306 onward and 34117 onward | Additional directed coverage for specific amplitude intervals embedded in analytical high-energy remarks | [11](#c11) |
| 36374 onward and 36671–37126 | Mixed near-degenerate example; two-sign boundary criterion, real-kernel Schur hierarchy, neutral-ray coincidences and limits of differential symmetries | [11](#c11), [12](#c12), [14](#c14), [16](#c16) |
| 39333 onward and 39400–40324 | Quantitative near-flat sets, compact moment test, all-energy restrictions on benchmark eigenvectors, local sharpness examples, exact balanced crossings and the final interval certificates | [10](#c10), [11](#c11), [13](#c13), [14](#c14), [15](#c15), [16](#c16) |

### Find every entry grouped under one idea

The numbers below are the original ledger identifiers. A row collects every entry whose **primary** route is that cluster. The source-order index below gives its additional routes and line range. Remark numbers are assigned here in source order because the ledger identifies its remarks by title.

| Cluster | Numbered classes | Remarks |
| --- | --- | --- |
| [01](#c01) | 43, 211, 540 | 41, 43, 45 |
| [02](#c02) | 1–4, 11–12, 97, 112, 152, 157, 177, 179, 213, 217–218, 222, 229–231, 234, 244–245, 257, 267, 275, 506–507, 574, 577 | 42, 54 |
| [03](#c03) | 5–10, 69, 89, 91–92, 96, 101, 106–107, 110–111, 115, 126, 128, 130, 133, 135–136, 486–489, 491–494, 496, 498–502, 504–505, 544 | 25–27, 30, 38–40, 46 |
| [04](#c04) | 37–42, 44–46, 56, 59–60, 62, 141–151, 153–156, 158–165, 167–169, 171–175, 178, 181–184, 188, 192–193, 200, 202–203, 205–208, 215–216, 224–226, 235–236, 268 | 31, 51, 53, 60, 63, 65, 101–102, 109–111, 113 |
| [05](#c05) | 17–19, 30–34, 66–68, 71, 74, 118, 138–140, 166, 170, 176, 265 | 6–7, 28, 32–33 |
| [06](#c06) | 35–36, 47–48, 77–88, 90, 93–95, 98–100, 103–105, 108–109, 113–114, 117, 119, 121–122, 124–125, 127, 129, 131–132, 134, 137, 516, 520, 524, 531–532, 534 | 22–24, 37, 48, 125 |
| [07](#c07) | 14–16, 20–22, 295–300, 346–348, 350–351, 353–354, 473, 475–476, 478–480, 482–484, 513 | 80–81, 104 |
| [08](#c08) | 23–29, 70, 73, 75–76, 266, 269, 272–274, 276–281, 284–292, 294, 301, 303–308, 311–316, 318–323, 325–330, 332–335, 337, 339–340, 342–344, 349 | 18, 20, 66–79 |
| [09](#c09) | 355, 357–360, 362–366, 368–374, 376–381, 383–390, 392–398, 400–405, 407–412, 415–421, 423–428, 430–434, 436–440, 442–445, 447–450, 452–455, 457–460, 462–464, 466–467, 469–471 | 82–99 |
| [10](#c10) | 123, 232, 237–239, 242–243, 247–249, 252–256, 258, 263–264, 547–571 | 64, 151 |
| [11](#c11) | 49–55, 57–58, 61, 63–65, 72, 187, 220, 227, 233, 240–241, 250–251, 259–262, 270–271, 282–283, 293, 302, 309–310, 317, 324, 331, 336, 338, 341, 345, 352, 356, 361, 367, 375, 382, 391, 399, 406, 413–414, 422, 429, 435, 441, 446, 451, 456, 461, 465, 468, 472, 474, 477, 481, 485, 490, 495, 497, 503, 509, 518–519, 527, 533, 535, 537–538, 542, 546, 576 | 5, 8–17, 19, 103, 137, 141, 145, 153, 159 |
| [12](#c12) | 508, 510–512, 514–515, 517, 521–523, 525–526, 528–530, 536 | 21, 36, 44, 106–107, 119 |
| [13](#c13) | 13, 102, 116, 120, 180, 185–186, 190–191, 194–199, 201, 204, 209–210, 214, 219, 246, 545, 575 | 57, 136 |
| [14](#c14) | 189, 212, 221, 223, 228, 539, 541 | 35, 52, 55–56, 58–59, 61–62, 105, 108, 112, 117, 120–121, 123, 127–134, 139–140, 142–144, 147–150, 154, 156–158 |
| [15](#c15) | 572–573 | 50, 135, 138, 152 |
| [16](#c16) | 543 | 1–3, 118, 124, 126, 146, 155 |
| [Overview](#setup) | — | 4, 29, 34, 47, 49, 100, 114–116, 122 |

### Complete index in the original order

Open a block to look up a class or an intervening remark. The final block includes every remark written after Class 577.

**Lines 1–4.** Title, original target and the Bloch-fibre criterion. [Definitions](#setup)

<details>
<summary>Classes 01–50 and their remarks</summary>

| Ledger lines | Entry | Source heading | Cluster |
| --- | --- | --- | --- |
| 5–12 | Class 01 | Constant matrices and scalar modulation | [02](#c02) |
| 13–16 | Class 02 | Fourier support in a proper linear subspace | [02](#c02) |
| 17–20 | Class 03 | Reflection symmetry | [02](#c02) · [12](#c12) |
| 21–24 | Class 04 | Periodic coordinates that make the matrix a scalar multiple of a constant | [02](#c02) |
| 25–28 | Class 05 | Arbitrary layered background with transverse-analytic scalar modulation | [03](#c03) · [07](#c07) |
| 29–42 | Class 06 | Weighted products and closed transverse mixed forms | [03](#c03) |
| 43–48 | Class 07 | Commuting transverse operators and near-constant longitudinal profiles | [03](#c03) · [07](#c07) |
| 49–57 | Class 08 | Integrated normalized profile variation and strong axial diffusion | [03](#c03) · [07](#c07) |
| 58–61 | Class 09 | Moving transverse coordinates with a return map preserving joint eigenspaces | [03](#c03) · [07](#c07) |
| 62–70 | Class 10 | Small primitive of the optical frequency | [03](#c03) · [07](#c07) |
| 71–82 | Class 11 | Reflection in a moving frame on a finite cover | [02](#c02) · [12](#c12) |
| 83–86 | Class 12 | Vanishing Cotton tensor in dimension three | [02](#c02) |
| 87–90 | Class 13 | Generic coefficient arrays in a prescribed finite Fourier space | [13](#c13) |
| 91–94 | Class 14 | Sufficiently small analytic principal perturbations of a constant | [07](#c07) |
| 95–133 | Class 15 | Arbitrary positive analytic scalar contrast times small analytic anisotropy | [07](#c07) · [02](#c02) |
| 134–181 | Class 16 | Analytic coordinate changes of the small-anisotropy class | [07](#c07) · [02](#c02) |
| 182–234 | Class 17 | A matched axial subtraction with a closed mixed form | [05](#c05) |
| 235–268 | Class 18 | Arbitrary matched subtraction with weak horizontal conductivity | [05](#c05) |
| 269–321 | Class 19 | Density-matched subtraction in nonlinear periodic coordinates | [05](#c05) · [02](#c02) |
| 322–414 | Class 20 | Small finite Fourier perturbations of a nonconstant layered reference | [07](#c07) |
| 415–462 | Class 21 | Small perturbations of arbitrary mixed layered references | [07](#c07) |
| 463–486 | Class 22 | Arbitrary positive scalar factors on sufficiently fast mixed layers | [07](#c07) |
| 487–542 | Class 23 | Large transverse profile variation at weak transverse conductivity | [08](#c08) |
| 543–579 | Class 24 | Stretched layered references and optically layered transverse shapes | [08](#c08) |
| 580–659 | Class 25 | Arbitrary nonclosed optical mean at weak transverse conductivity | [08](#c08) |
| 660–707 | Class 26 | Large variable optical mean in a fine transverse period | [08](#c08) |
| 708–780 | Class 27 | A fixed two-variable optical mean near a constant | [08](#c08) |
| 781–831 | Class 28 | Arbitrary fixed optical profiles: deterministic windows and generic all-energy exclusion | [08](#c08) · [10](#c10) · [13](#c13) |
| 832–887 | Class 29 | Two fast transverse periods with coupling on the original torus | [08](#c08) |
| 888–958 | Class 30 | Exact sign comparison for a first axial harmonic | [05](#c05) |
| 959–1004 | Class 31 | Exact imaginary alignment along invariant directions | [05](#c05) · [02](#c02) |
| 1005–1015 | Remark 001 | Potential counterexamples and the missing full flat band | [16](#c16) · [14](#c14) · [11](#c11) |
| 1016–1186 | Remark 002 | Further counterexample search at fixed Fourier support | [16](#c16) · [14](#c14) · [11](#c11) |
| 1187–1251 | Class 32 | Finite axial sign certificates and a degree-two contrast-61 family | [05](#c05) |
| 1252–1302 | Class 33 | Optical-coordinate sign comparison near an arbitrary axial profile | [05](#c05) |
| 1303–1351 | Class 34 | Energy-matched nonstationary horizontal coefficients | [05](#c05) |
| 1352–1382 | Class 35 | One axial harmonic at arbitrary contrast, via real spectral slopes | [06](#c06) |
| 1383–1452 | Class 36 | Higher harmonics near an arbitrary-contrast first harmonic | [06](#c06) |
| 1453–1518 | Class 37 | Arbitrary axial degree and contrast at strong transverse conductivity | [04](#c04) |
| 1519–1592 | Class 38 | A strong transverse shift controls the second axial harmonic at fixed conductivity | [04](#c04) |
| 1593–1643 | Class 39 | Arbitrary axial profiles with rapid transverse oscillation at fixed conductivity | [04](#c04) |
| 1644–1678 | Class 40 | Stability at fixed transverse scale and isolated exceptional scales | [04](#c04) · [13](#c13) |
| 1679–1783 | Remark 003 | Counterexample search after Class 40 | [16](#c16) · [14](#c14) · [11](#c11) |
| 1784–1864 | Class 41 | Fast variation with arbitrary transverse envelopes in a layered metric | [04](#c04) |
| 1865–1910 | Class 42 | Large rapid modulation of a coupled no-flat reference | [04](#c04) |
| 1911–1973 | Class 43 | A bottom exclusion window and an exact test of the remaining energies | [01](#c01) · [04](#c04) · [11](#c11) |
| 1974–2011 | Class 44 | Averaged shell suppression with a transverse matrix depending on both coordinates | [04](#c04) |
| 2012–2079 | Class 45 | Mixed layered transverse matrices and two independently fast scales | [04](#c04) |
| 2080–2102 | Class 46 | Stability under weak transverse convergence at fixed conductivity | [04](#c04) |
| 2103–2146 | Class 47 | Higher-order real crossing tests and finite axial boundary traces | [06](#c06) · [11](#c11) |
| 2147–2230 | Remark 004 | Research assessment after Class 47 and priorities for the fixed-tensor problem | [Overview](#setup) |
| 2231–2281 | Class 48 | An exact all-energy certificate for the frozen degree-two benchmark | [06](#c06) · [05](#c05) |
| 2282–2345 | Class 49 | A fixed test beyond the raw sign comparison and its lower-energy exclusion | [11](#c11) · [05](#c05) |
| 2346–2395 | Class 50 | A larger analytic window from the conserved label and parity | [11](#c11) · [06](#c06) |

</details>

<details>
<summary>Classes 51–100 and their remarks</summary>

| Ledger lines | Entry | Source heading | Cluster |
| --- | --- | --- | --- |
| 2396–2424 | Class 51 | A paper certificate in a disconnected intermediate interval | [11](#c11) |
| 2425–2488 | Class 52 | Certified connected intermediate window for the fixed Class 49 tensor | [11](#c11) |
| 2489–2514 | Class 53 | Positive Fourier-square brackets for general finite-Fourier tensors | [11](#c11) |
| 2515–2533 | Class 54 | A wider certified window for the fixed Class 49 tensor | [11](#c11) |
| 2534–2560 | Class 55 | A stronger lower bound that retains the dominant Fourier channels | [11](#c11) |
| 2561–2637 | Class 56 | An explicit high-energy endpoint for the fixed Class 49 tensor | [04](#c04) · [05](#c05) · [11](#c11) |
| 2638–2650 | Class 57 | Bounded energy exclusion in a neighborhood with unrestricted Fourier support | [11](#c11) |
| 2651–2666 | Class 58 | A larger connected real-fiber window for the fixed Class 49 tensor | [11](#c11) |
| 2667–2794 | Class 59 | A high-energy comparison that retains resonant transverse couplings | [04](#c04) · [05](#c05) |
| 2795–2821 | Class 60 | Uniform high-energy exclusion from line averages in stationary transverse geometry | [04](#c04) · [05](#c05) |
| 2822–2841 | Class 61 | Real-fiber certificates up to the complex comparison window | [11](#c11) |
| 2842–2949 | Class 62 | Vertical-row detuning at fixed conductivity | [04](#c04) · [05](#c05) · [11](#c11) |
| 2950–3048 | Class 63 | Exact four-row complex Schur certificates through the middle window | [11](#c11) · [05](#c05) |
| 3049–3081 | Class 64 | A convergent complex Fourier test with a two-sided residual | [11](#c11) · [05](#c05) |
| 3082–3184 | Class 65 | The fixed Class 49 tensor has no flat bands at any energy | [11](#c11) · [05](#c05) |
| 3185–3288 | Remark 005 | Paper estimates for the fixed Class 49 tensor | [11](#c11) · [05](#c05) · [04](#c04) |
| 3289–3330 | Class 66 | Matched moving transverse coefficients from a line-signed reference | [05](#c05) |
| 3331–3367 | Class 67 | Intrinsically variable transverse metrics at fixed positive matching | [05](#c05) |
| 3368–3423 | Class 68 | A quantitative optical criterion at fixed transverse conductivity | [05](#c05) |
| 3424–3472 | Class 69 | Exact channel separation with independent transverse profiles and a varying density | [03](#c03) |
| 3473–3508 | Remark 006 | From matched and separated tensors to a moving principal block | [05](#c05) · [03](#c03) |
| 3509–3561 | Class 70 | Independently moving transverse shapes with a prescribed axial coefficient | [08](#c08) |
| 3562–3603 | Class 71 | Pointwise weighted optical bounds for matched tensors | [05](#c05) |
| 3604–3637 | Class 72 | Growing exclusion windows under unrestricted principal perturbations | [11](#c11) · [10](#c10) |
| 3638–3695 | Remark 007 | High-energy tests for the independent trace-free perturbation | [05](#c05) · [14](#c14) · [11](#c11) |
| 3696–3848 | Remark 008 | Two paper comparisons for the original Class 49 coefficient | [11](#c11) · [05](#c05) · [04](#c04) |
| 3849–4025 | Remark 009 | Paper exclusion for the Class 49 tensor above normalized energy $15.04$ | [11](#c11) · [05](#c05) · [04](#c04) |
| 4026–4119 | Remark 010 | Two real-fiber exclusions and a limitation of the quartic comparison | [11](#c11) · [05](#c05) · [04](#c04) |
| 4120–4194 | Remark 011 | Sharper endpoints and additional intervals for the Class 49 tensor | [11](#c11) · [05](#c05) · [04](#c04) |
| 4195–4425 | Remark 012 | Retaining the horizontal Fourier coupling for the Class 49 tensor | [11](#c11) · [05](#c05) · [04](#c04) |
| 4426–4565 | Remark 013 | Weighted real-fiber bounds through $2.10$ and from $2.218$ to $2.379$ | [11](#c11) · [05](#c05) · [04](#c04) |
| 4566–4601 | Remark 014 | A quadratic inverse bound joins the Class 49 paper coverage above $3.95$ | [11](#c11) · [05](#c05) · [04](#c04) |
| 4602–4671 | Remark 015 | A lower imaginary axial phase extends the Class 49 interval through $3.655$ | [11](#c11) · [05](#c05) · [04](#c04) |
| 4672–4708 | Remark 016 | A boundary Green estimate closes the Class 49 gap through $2.43$ | [11](#c11) · [05](#c05) · [04](#c04) |
| 4709–4782 | Remark 017 | The Class 49 paper exclusion is continuous through $3.655$ | [11](#c11) · [05](#c05) · [04](#c04) |
| 4783–4881 | Class 73 | Moving transverse anisotropy with a direction-independent shell average | [08](#c08) · [05](#c05) |
| 4882–4900 | Class 74 | Arbitrary axial profiles with a large variable matching reserve | [05](#c05) |
| 4901–4963 | Remark 018 | Turning-point obstruction and the next test for curved transverse metrics | [08](#c08) · [04](#c04) |
| 4964–5147 | Remark 019 | Paper proof at all energies for the exact Class 49 tensor | [11](#c11) · [05](#c05) · [04](#c04) |
| 5148–5199 | Class 75 | Arbitrary curved transverse references with a spatially adjusted matching scale | [08](#c08) · [05](#c05) |
| 5200–5236 | Class 76 | Enlarged energy windows from finitely many angular moments | [08](#c08) · [10](#c10) |
| 5237–5297 | Remark 020 | Curved-shell averaging can lose derivatives at a hyperbolic geodesic | [08](#c08) · [04](#c04) |
| 5298–5375 | Class 77 | Exact antiperiodic splitting with a nonclosed mixed slope | [06](#c06) |
| 5376–5397 | Class 78 | Exact second-harmonic cancellation followed by ground-state transport | [06](#c06) |
| 5398–5437 | Remark 021 | Raw transmission positivity fails for block-diagonal Fourier tensors | [12](#c12) |
| 5438–5493 | Class 79 | Two simultaneous antiperiodic cuts for moving mixed conductivity | [06](#c06) |
| 5494–5545 | Class 80 | Two cuts with time-dependent mixed terms in the third direction | [06](#c06) |
| 5546–5560 | Class 81 | Joint first harmonics and second harmonics after ground-state transport | [06](#c06) |
| 5561–5594 | Remark 022 | A real eigenkernel test for one moving principal crossing | [06](#c06) · [14](#c14) |
| 5595–5636 | Class 82 | Real-phase elimination with three or more simultaneous cuts | [06](#c06) |
| 5637–5658 | Class 83 | Upper-triangular phase combinations for strongly correlated means | [06](#c06) |
| 5659–5692 | Class 84 | A periodic third cut with a varying diagonal coefficient | [06](#c06) |
| 5693–5732 | Remark 023 | Localizing the remaining principal crossing on actual eigenvectors | [06](#c06) · [14](#c14) |
| 5733–5758 | Class 85 | Mixed periodic and antiperiodic cuts without a zero-row contrast penalty | [06](#c06) |
| 5759–5813 | Class 86 | Two periodic cuts with a genuinely moving transverse block | [06](#c06) |
| 5814–5848 | Class 87 | A moving curved transverse block with one periodic and one antiperiodic phase | [06](#c06) |
| 5849–5860 | Remark 024 | The single broken cut after eliminating exterior Fourier rows | [06](#c06) · [14](#c14) |
| 5861–5879 | Class 88 | Using the first-row reserve on the actual derivative kernel | [06](#c06) |
| 5880–5894 | Class 89 | Escape along every marked phase line in two dimensions | [03](#c03) |
| 5895–5937 | Class 90 | Omit both periodic zero sectors before testing the real phase derivatives | [06](#c06) |
| 5938–5960 | Remark 025 | What phase-line escape resolves and the next broken-cut test | [03](#c03) · [06](#c06) |
| 5961–5990 | Class 91 | Escape on a marked phase line with magnetic terms and finitely many coupled channels | [03](#c03) |
| 5991–6012 | Class 92 | Independent angular changes of coordinates for arbitrary mixed layers | [03](#c03) · [07](#c07) |
| 6013–6037 | Class 93 | A mixed periodic and antiperiodic cut with different weights in the two sign products | [06](#c06) |
| 6038–6087 | Class 94 | Exact finite Fourier blocks between signed tails | [06](#c06) · [03](#c03) |
| 6088–6096 | Remark 026 | How far finite-block escape and sign-dependent dominance reach | [03](#c03) · [06](#c06) |
| 6097–6141 | Class 95 | Three simultaneous cuts with weights chosen from the preceding signs | [06](#c06) |
| 6142–6159 | Class 96 | Magnetic phase-line escape with a common height coordinate or a triangular connection | [03](#c03) |
| 6160–6187 | Class 97 | Finite-Fourier tensors from nonlinear coordinate changes and graph reflections | [02](#c02) |
| 6188–6205 | Class 98 | One antiperiodic half decomposition and one tunable finite Fourier block | [06](#c06) |
| 6206–6232 | Remark 027 | The limits of growing magnetic blocks and of exact finite reducing spaces | [03](#c03) · [06](#c06) |
| 6233–6262 | Class 99 | Mixed periodic cuts with weights depending on preceding signs | [06](#c06) |
| 6263–6287 | Class 100 | Two projective angular changes with ellipticity as the only size condition | [06](#c06) |

</details>

<details>
<summary>Classes 101–150 and their remarks</summary>

| Ledger lines | Entry | Source heading | Cluster |
| --- | --- | --- | --- |
| 6288–6318 | Class 101 | Two principal-coupled Fourier rows with a conformal transverse block | [03](#c03) · [06](#c06) |
| 6319–6332 | Class 102 | The exact unmatched trace-free path outside a countable set of amplitudes | [13](#c13) · [11](#c11) · [14](#c14) |
| 6333–6386 | Remark 028 | Large-height phase estimates fail on the exact unmatched benchmark | [05](#c05) · [14](#c14) · [11](#c11) |
| 6387–6471 | Remark 029 | Technique inventory, least proved hypotheses, and choice of proof route | [Overview](#setup) |
| 6472–6519 | Class 103 | A finite comparison matrix for the periodic zero-row couplings | [06](#c06) |
| 6520–6529 | Class 104 | Closed comparison margins for the constant substitution test | [06](#c06) |
| 6530–6547 | Class 105 | Two independently varying projective radii at the ellipticity threshold | [06](#c06) |
| 6548–6580 | Class 106 | Matrix phase-line escape from one first-order comparison phase | [03](#c03) |
| 6581–6600 | Class 107 | Distinct constant channel metrics with first-order coupling | [03](#c03) |
| 6601–6615 | Remark 030 | A finite-Fourier obstruction for unrestricted matrix magnetic coupling | [03](#c03) · [06](#c06) |
| 6616–6668 | Remark 031 | Bounded axial height requires angular phase selection at the prescribed energy | [04](#c04) · [05](#c05) |
| 6669–6704 | Class 108 | Ellipticity suffices for three independent diagonal harmonics and constant mixed entries | [06](#c06) |
| 6705–6723 | Class 109 | Positive semidefinite comparison matrices suffice for the zero-row criterion | [06](#c06) |
| 6724–6754 | Class 110 | First-order coupling between curved channels with a common height coordinate | [03](#c03) |
| 6755–6790 | Class 111 | Polynomial comparison at bounded imaginary height for arbitrary mixed layers | [03](#c03) · [05](#c05) |
| 6791–6815 | Class 112 | Finite-Fourier mixed tensors from rational shears of balanced moving layers | [02](#c02) · [08](#c08) |
| 6816–6876 | Class 113 | Two antiperiodic cuts with different weights for opposite sign products | [06](#c06) |
| 6877–6896 | Class 114 | Closed adverse ratios for two periodic cuts and independent primitive periods | [06](#c06) |
| 6897–6942 | Class 115 | Sharper bounded-height inverses and perturbation windows for mixed layers | [03](#c03) · [10](#c10) · [11](#c11) |
| 6943–6956 | Class 116 | Computable transcendental amplitudes for the literal unmatched tensor | [13](#c13) |
| 6957–6975 | Remark 032 | The actual unmatched axial coupling away from the angular turning region | [05](#c05) · [14](#c14) · [11](#c11) |
| 6976–7033 | Class 117 | Boundary trace comparison for two antiperiodic cuts | [06](#c06) |
| 7034–7095 | Class 118 | A bounded sign crossing with a nonclosed mixed slope and matched moving angular coefficient | [05](#c05) |
| 7096–7128 | Class 119 | Sign-dependent weights with two nonstationary passive drifts | [06](#c06) |
| 7129–7146 | Class 120 | Prescribed noncomputable amplitudes and effective exceptions | [13](#c13) · [11](#c11) |
| 7147–7179 | Remark 033 | An orthogonal two-row Schur reduction for the literal unmatched tensor | [05](#c05) · [14](#c14) · [11](#c11) |
| 7180–7288 | Remark 034 | Routes to the full finite-Fourier conjecture after Class 120 | [Overview](#setup) |
| 7289–7303 | Remark 035 | Fourier zero constraints for a hypothetical flat band | [14](#c14) · [16](#c16) |
| 7304–7357 | Class 121 | Two complex phase derivatives with unrestricted sign weights | [06](#c06) · [05](#c05) |
| 7358–7417 | Class 122 | Rational boundary trace comparisons for two varying mixed drifts | [06](#c06) |
| 7418–7450 | Class 123 | Higher-order coordinate cancellation and growing exclusion windows | [10](#c10) · [08](#c08) |
| 7451–7485 | Remark 036 | A one-sided normal transmission comparison on a pole-free seam | [12](#c12) |
| 7486–7532 | Class 124 | Inclined complex phase tests at unbounded diagonal contrast | [06](#c06) · [05](#c05) |
| 7533–7601 | Class 125 | Variable projective radii and independent mixed harmonic phases | [06](#c06) |
| 7602–7626 | Class 126 | Quadratic first integrals give exact finite angular blocks | [03](#c03) |
| 7627–7646 | Remark 037 | Combining an inclined pair with later real phase directions | [06](#c06) · [14](#c14) |
| 7647–7721 | Class 127 | Separate reserves on the two sides of an own Fourier crossing | [06](#c06) |
| 7722–7763 | Class 128 | Cofactor realizations of the commuting angular comparison | [03](#c03) · [02](#c02) |
| 7764–7772 | Remark 038 | Scope of two-torus angular blocks and the next comparisons | [03](#c03) · [02](#c02) |
| 7773–7828 | Class 129 | Correlated signed diagonal and mixed phase derivatives | [06](#c06) |
| 7829–7869 | Class 130 | Exact ordinary-mass cofactor geometry at the original period | [03](#c03) · [02](#c02) |
| 7870–7892 | Remark 039 | Original-period finite-Fourier cofactor cases and limits of exact mass flattening | [03](#c03) · [02](#c02) |
| 7893–7960 | Class 131 | Correlated signed derivatives with sector-dependent weights | [06](#c06) |
| 7961–8014 | Remark 040 | A full-space Riccati comparison fails for some literal cofactor tensors | [03](#c03) · [02](#c02) |
| 8015–8080 | Class 132 | A joint comparison for the two linked phase derivatives | [06](#c06) |
| 8081–8150 | Class 133 | Original-period cofactor tensors with a different escaping coordinate | [03](#c03) |
| 8151–8166 | Remark 041 | The universal low-energy exclusion and the Armstrong–Kuusi–Smart theorem | [01](#c01) |
| 8167–8196 | Remark 042 | Second-order correctors and a single matrix direction | [02](#c02) · [11](#c11) |
| 8197–8230 | Class 134 | Nonnegative joint phase forms with a strict reserve on part of the cell | [06](#c06) |
| 8231–8266 | Class 135 | Cofactor profiles close in integral to a short-period reference | [03](#c03) · [07](#c07) |
| 8267–8316 | Remark 043 | Explicit extensions of the universal low-energy interval | [01](#c01) |
| 8317–8340 | Remark 044 | A crossed boundary sign test for a glide | [12](#c12) |
| 8341–8391 | Class 136 | Cofactor profiles with small occupation discrepancy | [03](#c03) · [07](#c07) |
| 8392–8434 | Class 137 | Nonnegative phase forms with finite-dimensional nullspaces | [06](#c06) |
| 8435–8476 | Remark 045 | More low-energy intervals from higher free Fourier shells | [01](#c01) |
| 8477–8513 | Remark 046 | What the occupation and phase-form routes can prove next | [03](#c03) · [06](#c06) |
| 8514–8616 | Remark 047 | Comparative review of the all-energy and high-energy proof strategies through Class 137 | [Overview](#setup) |
| 8617–8698 | Class 138 | Closed complex sign comparisons at a bounded seed height | [05](#c05) |
| 8699–8723 | Class 139 | Finite passive phase escape for a closed complex test | [05](#c05) |
| 8724–8772 | Class 140 | Rank-free closure of the complex sign comparison | [05](#c05) |
| 8773–8848 | Class 141 | Fixed-height escape for rank-one principal variation in an irrational direction | [04](#c04) · [05](#c05) · [03](#c03) |
| 8849–8857 | Remark 048 | Two checks for extending the closed phase tests | [06](#c06) · [14](#c14) |
| 8858–9011 | Remark 049 | What remains of the finite-Fourier conjecture and a plan for a full proof | [Overview](#setup) |
| 9012–9110 | Class 142 | Irrational signed slabs over curved transverse layers | [04](#c04) · [05](#c05) · [03](#c03) |
| 9111–9151 | Class 143 | High-energy exclusion from a common weighted vertical spectrum | [04](#c04) · [03](#c03) · [05](#c05) |
| 9152–9172 | Class 144 | Curved-layer tensors with no fixed flux direction after shear | [04](#c04) · [02](#c02) · [05](#c05) |
| 9173–9221 | Class 145 | Keeping the full axial optical profile and transporting the result with ordinary mass | [04](#c04) · [02](#c02) · [05](#c05) · [03](#c03) |
| 9222–9332 | Class 146 | Fixed Fourier shifts through rotating channels and multiple transverse wells | [04](#c04) |
| 9333–9380 | Class 147 | A rational axial direction with an arbitrary retained axial profile and curved transverse layers | [04](#c04) |
| 9381–9424 | Class 148 | Smooth transverse layers and the countable set of resonant optical scales | [04](#c04) · [13](#c13) · [03](#c03) |
| 9425–9495 | Class 149 | An arbitrary nonfactorable axial mean on a rational axis | [04](#c04) |
| 9496–9550 | Class 150 | Arbitrary stationary mixed slopes on the rational axial geometry | [04](#c04) |

</details>

<details>
<summary>Classes 151–200 and their remarks</summary>

| Ledger lines | Entry | Source heading | Cluster |
| --- | --- | --- | --- |
| 9551–9644 | Class 151 | Two angular variables with additive mass and no angular translation symmetry | [04](#c04) · [03](#c03) |
| 9645–9673 | Class 152 | Literal finite-Fourier tensors from a joint rational shear and an optical coordinate | [02](#c02) · [03](#c03) |
| 9674–9741 | Class 153 | Linked axial and angular phases with additive angular mass | [04](#c04) |
| 9742–9783 | Class 154 | Uniform exclusion for one-coordinate multipliers at arbitrary angular frequency | [04](#c04) |
| 9784–9825 | Class 155 | Joint fast angular modulation at arbitrary fixed amplitude | [04](#c04) |
| 9826–9889 | Class 156 | Fixed optical profiles with a genuine interval of resonant angular actions | [04](#c04) |
| 9890–9945 | Class 157 | Finite Fourier tensors with moving principal layers in every affine marking | [02](#c02) · [04](#c04) · [10](#c10) |
| 9946–9988 | Class 158 | Strong three-variable modulation at fast vertical frequency in a finite-Fourier tensor | [04](#c04) |
| 9989–10039 | Class 159 | Uniform high-energy exclusion with one arbitrarily rough angular coordinate | [04](#c04) |
| 10040–10108 | Class 160 | All energies from a large product of two independent transverse stiffnesses | [04](#c04) |
| 10109–10145 | Class 161 | Arbitrary smooth optical profiles with complementary angular actions | [04](#c04) |
| 10146–10180 | Class 162 | Arbitrary smooth transverse layers on the rational cyclic geometry | [04](#c04) |
| 10181–10231 | Class 163 | All energies at large transverse scale with a mixed stationary angular potential | [04](#c04) · [03](#c03) |
| 10232–10265 | Class 164 | Strong fast angular modulation with arbitrary smooth optical profiles | [04](#c04) |
| 10266–10275 | Remark 050 | Periodic elliptic spectra and ideal inclusions | [15](#c15) · [16](#c16) |
| 10276–10323 | Class 165 | Independent angular stiffnesses with a stationary mixed potential at their geometric mean | [04](#c04) · [03](#c03) |
| 10324–10371 | Class 166 | Moving transverse principal tensors with mixed coefficients at their natural anisotropic scale | [05](#c05) · [02](#c02) |
| 10372–10469 | Class 167 | Arbitrary irrational linked slopes in smooth additive angular geometry | [04](#c04) |
| 10470–10530 | Class 168 | Smooth cyclic layers in every horizontal direction | [04](#c04) |
| 10531–10554 | Class 169 | Strong fast vertical carriers at arbitrary irrational axial slope | [04](#c04) |
| 10555–10604 | Class 170 | Deterministic all-energy exclusion for strongly conducting matched moving layers | [05](#c05) |
| 10605–10642 | Class 171 | Joint horizontal and vertical carriers at fixed irrational scale | [04](#c04) |
| 10643–10649 | Remark 051 | What the retained-chain argument requires | [04](#c04) · [05](#c05) |
| 10650–10683 | Class 172 | All energies for strongly conducting rational cyclic layers with a fully mixed stationary scalar term | [04](#c04) |
| 10684–10734 | Class 173 | Uniform high-energy exclusion with both additive angular multipliers arbitrarily rough | [04](#c04) |
| 10735–10770 | Class 174 | Uniform all-direction cyclic exclusion with arbitrarily rough multipliers | [04](#c04) |
| 10771–10817 | Class 175 | Bounded reduced-energy windows for a strongly anisotropic nonseparable angular principal tensor | [04](#c04) · [10](#c10) |
| 10818–10861 | Class 176 | Strong matched moving layers with a genuinely nonstationary angular correction | [05](#c05) |
| 10862–10901 | Class 177 | An explicit pure finite-Fourier moving tensor from a matched imaginary phase and an exact Jacobian | [02](#c02) |
| 10902–10907 | Class 178 | A finite low-mode condition for deterministic all-energy exclusion | [04](#c04) |
| 10908–10925 | Remark 052 | Actual turning-region constraints for the fixed unmatched tensor | [14](#c14) · [04](#c04) |
| 10926–10934 | Remark 053 | A transfer test for higher-rank directional channels | [04](#c04) · [05](#c05) |
| 10935–10945 | Remark 054 | Rigidity of a stationary product-rule correction | [02](#c02) · [05](#c05) |
| 10946–11004 | Class 179 | Pure finite-Fourier tensors from simultaneous axial-angular Möbius changes | [02](#c02) |
| 11005–11048 | Class 180 | Two disjoint real Bloch spectra by varying only the density or the scalar potential | [13](#c13) |
| 11049–11099 | Class 181 | Stability when the optical geometry varies and irrational limits produce a linear residual drift | [04](#c04) |
| 11100–11109 | Class 182 | A uniform finite low-mode test across compact smooth optical families | [04](#c04) · [03](#c03) |
| 11110–11146 | Class 183 | Independent stiffnesses for cyclic layers with a full geometric-mean mixed potential | [04](#c04) |
| 11147–11190 | Class 184 | All independent cyclic and vertical stiffnesses for irrational shear without a mixed stationary angular potential | [04](#c04) |
| 11191–11218 | Remark 055 | Higher turning moments for exact kernels of the fixed unmatched tensor | [14](#c14) · [04](#c04) |
| 11219–11267 | Class 185 | Generic all-energy exclusion by a local scalar multiplier of any fixed principal tensor | [13](#c13) |
| 11268–11308 | Class 186 | Local unit-mass density deformations that give pure conductivities unchanged outside the patch | [13](#c13) · [02](#c02) |
| 11309–11349 | Class 187 | A deterministic grid comparison for finite energy windows of each fixed conformal shape | [11](#c11) |
| 11350–11400 | Class 188 | Independent cyclic and vertical stiffnesses at arbitrary slopes, retaining helical phase couplings | [04](#c04) |
| 11401–11429 | Class 189 | A no-flat test at a specified energy from nodal-domain winding | [14](#c14) |
| 11430–11455 | Remark 056 | Two obstructions for the fixed unmatched tensor | [14](#c14) · [04](#c04) |
| 11456–11504 | Class 190 | Generic all-energy exclusion while changing only one rank-one principal entry | [13](#c13) |
| 11505–11527 | Class 191 | A fixed finite Fourier panel for all energies under a uniform high-energy estimate | [13](#c13) |
| 11528–11551 | Class 192 | Unrestricted smooth stationary angular coupling at fully independent slopes | [04](#c04) |
| 11552–11586 | Class 193 | Smooth infinite angular tails with logarithmic control at reciprocal slopes | [04](#c04) |
| 11587–11616 | Class 194 | All-energy conformal perturbations within the original tensor degree for projectively reflective shapes | [13](#c13) |
| 11617–11635 | Class 195 | All-energy scalar perturbations on arbitrarily sparse prescribed high frequencies | [13](#c13) |
| 11636–11669 | Class 196 | Changing a single constant diagonal coefficient generically excludes every flat energy | [13](#c13) |
| 11670–11685 | Class 197 | A variable rank-one direction from a periodic flow or a one-dimensional profile | [13](#c13) |
| 11686–11693 | Remark 057 | What single-parameter exclusion proves and what the fixed-tensor problem needs | [13](#c13) |
| 11694–11705 | Remark 058 | Finite Bloch characters in the nodal winding test | [14](#c14) |
| 11706–11753 | Class 198 | A uniform finite list of constant adjustments for every bounded energy window | [13](#c13) · [11](#c11) |
| 11754–11803 | Class 199 | Variable axial profiles and higher-rank increments with separated limiting spectra | [13](#c13) · [03](#c03) |
| 11804–11852 | Class 200 | Arbitrary smooth stationary angular coupling under a reciprocal signed axial test | [04](#c04) |

</details>

<details>
<summary>Classes 201–250 and their remarks</summary>

| Ledger lines | Entry | Source heading | Cluster |
| --- | --- | --- | --- |
| 11853–11868 | Class 201 | A finite phase panel can separate limiting spectra even when every pair intersects | [13](#c13) · [03](#c03) |
| 11869–11890 | Class 202 | Arbitrary smooth angular coupling with scalar reciprocal channels at rational axial slope | [04](#c04) · [03](#c03) |
| 11891–11907 | Class 203 | A relative-energy improvement of the logarithmic angular-tail test | [04](#c04) · [03](#c03) |
| 11908–11925 | Class 204 | A computable transcendental adjustment shared by all algebraic finite-Fourier bases | [13](#c13) |
| 11926–11946 | Class 205 | Arbitrary slopes and unrestricted smooth angular coupling in constant optical layers | [04](#c04) |
| 11947–11980 | Class 206 | A constant vertical kinetic coefficient suffices for arbitrary smooth angular coupling | [04](#c04) |
| 11981–12007 | Class 207 | Upper vertical band edges control the remaining angular count | [04](#c04) |
| 12008–12020 | Remark 059 | Diagnosing a fixed collision and narrowing the remaining proof | [14](#c14) · [13](#c13) |
| 12021–12089 | Class 208 | Full smooth angular coupling at arbitrary cyclic slopes and stiffness ratios | [04](#c04) · [03](#c03) |
| 12090–12114 | Class 209 | Generic all-energy exclusion by varying only one mixed principal entry | [13](#c13) |
| 12115–12132 | Class 210 | Generic no-flat tensors with the pointwise principal eigenvalues prescribed | [13](#c13) |
| 12133–12149 | Class 211 | Deterministic energy windows with a solenoidal mixed block and moving passive tensor | [01](#c01) · [11](#c11) |
| 12150–12169 | Class 212 | A phase-period test at a prescribed energy, allowing nodal zeros | [14](#c14) |
| 12170–12185 | Class 213 | Infinite moving-frame return yields a fixed all-energy symmetry | [02](#c02) |
| 12186–12208 | Class 214 | Constant-mode adjustment with exact invariants of the mean tensor | [13](#c13) |
| 12209–12215 | Remark 060 | What the full cyclic proof changes | [04](#c04) · [05](#c05) |
| 12216–12279 | Class 215 | Independent cyclic stiffnesses on irrational horizontal axes | [04](#c04) · [03](#c03) |
| 12280–12307 | Class 216 | Axially moving scalar terms at a growing scale in cyclic layers | [04](#c04) · [03](#c03) |
| 12308–12333 | Class 217 | Ordinary-mass finite-Fourier moving tensors from the growing scalar comparison | [02](#c02) |
| 12334–12348 | Class 218 | Unmatched moving Möbius conductivities at each prescribed angular stiffness | [02](#c02) |
| 12349–12378 | Class 219 | Pointwise determinant-preserving paths from arbitrary positive tensors | [13](#c13) |
| 12379–12418 | Class 220 | A uniform fixed-amplitude window for the literal unmatched tensor | [11](#c11) |
| 12419–12448 | Class 221 | Fixed-energy current tests for multiple states and localized vortices | [14](#c14) |
| 12449–12462 | Class 222 | Full-scale co-moving scalar coupling and fixed-amplitude pure moving tensors | [02](#c02) |
| 12463–12493 | Class 223 | A compact-operator test for all candidate energies of the fixed unmatched tensor | [14](#c14) · [11](#c11) |
| 12494–12500 | Remark 061 | Progress beyond stationary rows and the prescribed benchmark | [14](#c14) · [13](#c13) |
| 12501–12505 | Remark 062 | Remove all known plane-wave branches before the neutral-ray test | [14](#c14) · [13](#c13) |
| 12506–12536 | Class 224 | A growing no-flat window for moving angular principal coefficients | [04](#c04) · [10](#c10) · [08](#c08) |
| 12537–12564 | Class 225 | Larger moving-principal windows for motion along a stiff angular direction | [04](#c04) · [10](#c10) |
| 12565–12584 | Class 226 | Adapted infinite Fourier tails on irrational horizontal axes | [04](#c04) |
| 12585–12620 | Class 227 | Exact exclusion through $4.1\pi^2$ for every fixed unmatched amplitude | [11](#c11) |
| 12621–12641 | Class 228 | Second-order compact certificates and simultaneous phase tests at neutral-ray candidates | [14](#c14) · [11](#c11) |
| 12642–12659 | Class 229 | Full-scale co-moving scalar coupling at all cyclic slopes and ratios | [02](#c02) · [03](#c03) |
| 12660–12666 | Remark 063 | The remaining fixed-tensor comparison | [04](#c04) · [05](#c05) |
| 12667–12697 | Class 230 | Literal all-energy tensors from variable-modulus moving Möbius maps | [02](#c02) · [03](#c03) |
| 12698–12757 | Class 231 | All-energy exclusion under a bounded isospectral angular generator | [02](#c02) · [03](#c03) |
| 12758–12799 | Class 232 | A linearly growing exclusion window for fast axial modulation | [10](#c10) |
| 12800–12812 | Class 233 | The fixed unmatched tensor through $4.22\pi^2$ | [11](#c11) |
| 12813–12852 | Class 234 | Exact matching in a trigonometric coordinate frame | [02](#c02) |
| 12853–12874 | Class 235 | A stationary angular principal part at fixed scale with arbitrary moving scalar | [04](#c04) · [03](#c03) |
| 12875–12924 | Class 236 | Uniform high-energy exclusion at large angular stiffness by an axial phase gauge | [04](#c04) · [03](#c03) |
| 12925–12981 | Class 237 | Fast principal modulation with a stationary leading correction | [10](#c10) |
| 12982–13021 | Class 238 | Odd fast harmonics and the $M^{3/2}$ energy window | [10](#c10) |
| 13022–13065 | Class 239 | General fast matrix textures with the Class 49 layered mean | [10](#c10) · [08](#c08) |
| 13066–13125 | Class 240 | The fixed unmatched tensor through $5.55\pi^2$ | [11](#c11) |
| 13126–13142 | Remark 064 | The next threshold for fast principal corrections | [10](#c10) |
| 13143–13153 | Class 241 | The fixed unmatched tensor through $5.80\pi^2$ | [11](#c11) |
| 13154–13217 | Class 242 | Subquadratic windows with finitely many fast Fourier harmonics | [10](#c10) |
| 13218–13229 | Class 243 | Subquadratic windows with order-one mixed coefficients | [10](#c10) |
| 13230–13283 | Class 244 | Exact pole cancellation for moving Möbius frames and variable angular matrices | [02](#c02) |
| 13284–13297 | Class 245 | Rational moving frames with passive denominator clearing | [02](#c02) |
| 13298–13326 | Class 246 | Generic fixed axial profiles with no flat bands for all large stiffnesses | [13](#c13) |
| 13327–13338 | Class 247 | Fixed-amplitude sequences whose window exponent tends to two | [10](#c10) · [08](#c08) |
| 13339–13368 | Class 248 | A fixed finite-Fourier texture at $M^{5/3}$ with exact $\alpha_\#$ | [10](#c10) |
| 13369–13401 | Class 249 | Every subquadratic exponent with exact $\alpha_\#$ and a fixed texture | [10](#c10) |
| 13402–13450 | Class 250 | The fixed unmatched tensor through 8.10$\pi^2$ and a full relative coefficient neighborhood | [11](#c11) |

</details>

<details>
<summary>Classes 251–300 and their remarks</summary>

| Ledger lines | Entry | Source heading | Cluster |
| --- | --- | --- | --- |
| 13451–13474 | Class 251 | The fixed unmatched tensor through $8.85\pi^2$ | [11](#c11) |
| 13475–13496 | Remark 065 | A sharper turning-well reserve for the next fixed-tensor comparison | [04](#c04) · [05](#c05) |
| 13497–13533 | Class 252 | The quadratic window for arbitrary fast axial contrast at fixed harmonic mean | [10](#c10) |
| 13534–13556 | Class 253 | Exact $\alpha_\#$ at the quadratic scale with full fast mixed and angular entries | [10](#c10) · [08](#c08) |
| 13557–13593 | Class 254 | A common quadratic complex witness for reflected full fast textures | [10](#c10) |
| 13594–13616 | Class 255 | The common quadratic witness without fast reflection for block-diagonal textures | [10](#c10) |
| 13617–13641 | Class 256 | Exact fast angular and mass matching at the quadratic scale | [10](#c10) |
| 13642–13657 | Class 257 | All energies for small fixed fast-shear amplitudes at exact $\alpha_\#$ | [02](#c02) |
| 13658–13669 | Class 258 | Arbitrarily high powers for literal approximations of an exact volume transport | [10](#c10) |
| 13670–13712 | Class 259 | The fixed unmatched tensor through $9.70\pi^2$ with a sharper exterior | [11](#c11) |
| 13713–13731 | Class 260 | The fixed unmatched tensor through $10.15\pi^2$ | [11](#c11) |
| 13732–13756 | Class 261 | The fixed unmatched tensor through $10.60\pi^2$ | [11](#c11) |
| 13757–13779 | Class 262 | The fixed unmatched tensor through $10.70\pi^2$ | [11](#c11) |
| 13780–13821 | Class 263 | Quadratic exclusion for exactly matched rotating angular anisotropy | [10](#c10) · [08](#c08) |
| 13822–13883 | Class 264 | Curved fast angular profiles at the quadratic scale with exact $\alpha_\#$ | [10](#c10) · [08](#c08) |
| 13884–13915 | Class 265 | Arbitrary scalar contrast over a layered tensor with a common angular flux | [05](#c05) |
| 13916–13968 | Class 266 | All energies for a quantitative rotating fast shape at exact $\alpha_\#$ | [08](#c08) · [05](#c05) |
| 13969–13993 | Class 267 | An exact $\alpha_\#$ all-energy family by a marked shear neutralizing the large axial harmonic | [02](#c02) |
| 13994–14017 | Class 268 | All energies at exact $\alpha_\#$ with a stiff arbitrary horizontal layer | [04](#c04) |
| 14018–14098 | Class 269 | Fixed-amplitude all-energy rotating anisotropy by a paired fast Floquet gauge | [08](#c08) · [05](#c05) |
| 14099–14119 | Class 270 | The fixed unmatched tensor through $10.80\pi^2$ with a larger perturbation class | [11](#c11) |
| 14120–14142 | Class 271 | The fixed unmatched tensor through $11.20\pi^2$ | [11](#c11) |
| 14143–14153 | Remark 066 | Why the periodic fast matching uses a positive angular mean | [08](#c08) |
| 14154–14193 | Class 272 | All energies with simultaneous fast axial and transverse scalar modulation | [08](#c08) · [05](#c05) |
| 14194–14222 | Class 273 | An exact string-shell criterion for fixed fast amplitude | [08](#c08) · [05](#c05) |
| 14223–14262 | Class 274 | Noncircular fast shapes at exact $\alpha_\#$ for all energies | [08](#c08) · [05](#c05) |
| 14263–14300 | Class 275 | Literal mixed and variable-speed transports of the fixed-amplitude rotating family | [02](#c02) |
| 14301–14351 | Class 276 | Fast scalar matching on curved angular metrics without analytic assumptions | [08](#c08) |
| 14352–14429 | Class 277 | Full-contrast rotating anisotropy and fast scalar profiles at large matching strength | [08](#c08) · [05](#c05) |
| 14430–14464 | Class 278 | Large fast scalar contrast on an analytic curved angular metric | [08](#c08) |
| 14465–14482 | Class 279 | Long exclusion windows under independent anisotropic perturbations of the matched rotation | [08](#c08) · [10](#c10) |
| 14483–14496 | Class 280 | Deterministic all-energy large matching on curved stationary layers | [08](#c08) · [05](#c05) |
| 14497–14524 | Class 281 | Arbitrary prescribed axial profiles with a large matched fast reserve | [08](#c08) · [05](#c05) |
| 14525–14556 | Remark 067 | A rigidity test for exact direction-independent fast Floquet matching | [08](#c08) |
| 14557–14618 | Class 282 | The fixed unmatched tensor through $12.00\pi^2$ uniformly in amplitude | [11](#c11) |
| 14619–14659 | Class 283 | Stability on a certified window under finite Fourier moment bounds | [11](#c11) |
| 14660–14707 | Class 284 | All energies for arbitrary curved angular metrics with large fast matching | [08](#c08) · [05](#c05) |
| 14708–14801 | Class 285 | Arbitrary-period scalar matching for smooth curved angular metrics | [08](#c08) · [05](#c05) |
| 14802–14844 | Class 286 | Matched densities and arbitrary mixed frames at small stationary reserve | [08](#c08) · [05](#c05) |
| 14845–14867 | Remark 068 | Rigidity of exact Floquet calibration for curved commuting angular pencils | [08](#c08) |
| 14868–14931 | Class 287 | Arbitrary joint axial and angular waveforms in curved scalar matching | [08](#c08) · [02](#c02) · [05](#c05) |
| 14932–14993 | Class 288 | Arbitrary fast axial contrast with an approximately slow reciprocal match | [08](#c08) · [05](#c05) |
| 14994–15121 | Class 289 | Balanced fast axial and angular profiles with arbitrary axial shape | [08](#c08) · [05](#c05) |
| 15122–15201 | Class 290 | Independent fast waveforms for arbitrary axial profiles at weak angular scale | [08](#c08) · [05](#c05) |
| 15202–15254 | Class 291 | Arbitrary axial and angular waveforms without a common fast period | [08](#c08) · [05](#c05) |
| 15255–15299 | Class 292 | Arbitrary relative rotating contrast at small stationary reserve | [08](#c08) · [05](#c05) |
| 15300–15383 | Class 293 | The fixed unmatched tensor through $13.60\pi^2$ uniformly in amplitude | [11](#c11) · [05](#c05) |
| 15384–15396 | Class 294 | Independent fast profiles at fixed matching strength with small angular variation of the axial coefficient | [08](#c08) · [05](#c05) |
| 15397–15466 | Class 295 | Arbitrary moving matrix profiles with independent analytic principal perturbations | [07](#c07) · [08](#c08) |
| 15467–15499 | Class 296 | Fixed relative nonlayered perturbations whose frequencies lie on a fast sublattice | [07](#c07) · [08](#c08) |
| 15500–15524 | Class 297 | Fast principal perturbations on a screw-period lattice | [07](#c07) · [08](#c08) |
| 15525–15585 | Class 298 | Large zero-angular-mean insertions into fast stiff layered tensors | [07](#c07) · [08](#c08) |
| 15586–15624 | Class 299 | Support conditions that postpone the weak axial divisions | [07](#c07) · [08](#c08) · [09](#c09) |
| 15625–15652 | Class 300 | Fixed relative fast geometry with independent slow principal insertions | [07](#c07) · [08](#c08) |
| 15653–15680 | Remark 069 | A curved angular test for failure of direct anisotropic reserve absorption | [08](#c08) |

</details>

<details>
<summary>Classes 301–350 and their remarks</summary>

| Ledger lines | Entry | Source heading | Cluster |
| --- | --- | --- | --- |
| 15681–15744 | Class 301 | Arbitrary spatial phase shifts of a moving angular matrix | [08](#c08) |
| 15745–15824 | Class 302 | The fixed unmatched tensor through $14.40\pi^2$ uniformly in amplitude | [11](#c11) |
| 15825–15855 | Class 303 | Arbitrary spatial phase shifts of a full layered matrix, including mixed entries | [08](#c08) |
| 15856–15908 | Class 304 | Arbitrarily variable tempo in spatially dependent fast cells | [08](#c08) |
| 15909–15994 | Class 305 | Spatially varying matrix waveforms with a common angular optical norm | [08](#c08) |
| 15995–16023 | Class 306 | Slow envelopes of spatially varying fast waveforms at bounded transverse scale | [08](#c08) |
| 16024–16055 | Class 307 | Approximate optical matching and moving angular coordinates | [08](#c08) |
| 16056–16082 | Class 308 | Growing stiffness with slow time variation and an even fast waveform | [08](#c08) |
| 16083–16105 | Remark 070 | Angular density test for the common optical norm | [08](#c08) |
| 16106–16168 | Class 309 | The fixed unmatched tensor through $15.15\pi^2$ uniformly in amplitude | [11](#c11) |
| 16169–16182 | Class 310 | The fixed unmatched tensor through $15.20\pi^2$ uniformly in amplitude | [11](#c11) |
| 16183–16215 | Class 311 | Independent fast frequencies without a shared short axial period | [08](#c08) · [09](#c09) |
| 16216–16282 | Class 312 | Time-varying optical norms with a small angular displacement of the slow gauge | [08](#c08) |
| 16283–16306 | Class 313 | Growing transverse stiffness with a repeated nonhomothetic optical envelope | [08](#c08) |
| 16307–16384 | Class 314 | Arbitrarily many independent fast carriers with subexponential divisors | [08](#c08) · [09](#c09) |
| 16385–16406 | Class 315 | Individual analytic optical coboundaries and resonant carrier clusters | [08](#c08) · [09](#c09) |
| 16407–16430 | Class 316 | Independent fast carriers with a changing slow optical norm | [08](#c08) · [09](#c09) |
| 16431–16451 | Remark 071 | A spatial optical norm with trapped angular actions | [08](#c08) |
| 16452–16535 | Class 317 | The fixed unmatched tensor through $15.30\pi^2$ uniformly in amplitude | [11](#c11) |
| 16536–16562 | Class 318 | Small analytic canonical changes of the angular optical norm | [08](#c08) |
| 16563–16599 | Remark 072 | Which spatial optical norms can occur for a rotating profile | [08](#c08) |
| 16600–16692 | Class 319 | Common angular canonical coordinates for time-varying optical norms and mean drifts | [08](#c08) |
| 16693–16751 | Class 320 | Time-dependent angular reductions with a flat calibrated transport | [08](#c08) |
| 16752–16808 | Remark 073 | Every analytic strongly convex reversible planar norm is a rotating optical average | [08](#c08) |
| 16809–16873 | Class 321 | Trapped angular optical norms with a fast transverse sublattice | [08](#c08) |
| 16874–17042 | Class 322 | Arbitrarily large fast contrast on an exactly trapped angular optic | [08](#c08) |
| 17043–17087 | Class 323 | Slow modulation of arbitrarily large trapped contrast with a compensating mixed block | [08](#c08) |
| 17088–17102 | Remark 074 | What remains after switching the longitudinal direction | [08](#c08) |
| 17103–17224 | Class 324 | The fixed unmatched tensor through $15.60\pi^2$ uniformly in amplitude | [11](#c11) |
| 17225–17289 | Class 325 | Large nonclosed means from one angular carrier and from sheared waveforms | [08](#c08) |
| 17290–17428 | Class 326 | Large nonlayered optical tempo means on a higher angular carrier | [08](#c08) |
| 17429–17496 | Class 327 | Large nonlayered coexact means on a high angular sublattice | [08](#c08) |
| 17497–17556 | Class 328 | Every analytic circle profile after a suitable integer angular shear | [08](#c08) |
| 17557–17621 | Class 329 | Prescribed nonclosed means at their original frequencies | [08](#c08) |
| 17622–17682 | Class 330 | Exact trapped optics under slow modulation in a pure block tensor | [08](#c08) |
| 17683–17690 | Remark 075 | Frequency separation and the choice of trap direction | [08](#c08) · [07](#c07) |
| 17691–17762 | Class 331 | The fixed unmatched tensor through $15.65\pi^2$ uniformly in amplitude | [11](#c11) |
| 17763–17846 | Class 332 | Any prescribed finite-Fourier mean at a fixed trap direction and equal angular stretches | [08](#c08) |
| 17847–17921 | Class 333 | Any analytic mean with arbitrarily large fast-tempo contrast | [08](#c08) |
| 17922–18014 | Class 334 | Arbitrary slow modulation of the prescribed mean in a pure block tensor | [08](#c08) |
| 18015–18038 | Class 335 | Independent slow principal coefficients added at order $M^{-1}$ | [08](#c08) |
| 18039–18046 | Remark 076 | What the fixed-direction comparison requires | [08](#c08) · [07](#c07) |
| 18047–18135 | Class 336 | The fixed unmatched tensor through $15.70\pi^2$ uniformly in amplitude | [11](#c11) |
| 18136–18238 | Class 337 | Arbitrarily prescribed narrow-strip tempos at a fixed trapped layer | [08](#c08) |
| 18239–18269 | Remark 077 | An independent angular comparison and the next contrast threshold | [08](#c08) · [07](#c07) |
| 18270–18327 | Class 338 | The fixed unmatched tensor through $15.80\pi^2$ uniformly in amplitude | [11](#c11) |
| 18328–18482 | Class 339 | Arbitrary prescribed narrow-strip tempos over arbitrary trapped Schur profiles | [08](#c08) |
| 18483–18540 | Class 340 | Prescribed order-one fast mixed slopes over a sublinear angular layer | [08](#c08) |
| 18541–18548 | Remark 078 | Which angular changes preserve the native time strip | [08](#c08) · [07](#c07) |
| 18549–18640 | Class 341 | The fixed unmatched tensor through $16.10\pi^2$ uniformly in amplitude | [11](#c11) |
| 18641–18837 | Class 342 | Slowly modulated trapped angular layers with a fixed distribution | [08](#c08) |
| 18838–18983 | Class 343 | Separated angular actions over an arbitrary trapped layer | [08](#c08) |
| 18984–19051 | Class 344 | Two-angle separable layers changing shape in slow time | [08](#c08) |
| 19052–19064 | Remark 079 | Common angular actions and the role of separability | [08](#c08) · [07](#c07) |
| 19065–19135 | Class 345 | The fixed unmatched tensor through $16.20\pi^2$ uniformly in amplitude | [11](#c11) |
| 19136–19281 | Class 346 | General small two-angle perturbations of arbitrary trapped layers | [07](#c07) · [08](#c08) · [09](#c09) |
| 19282–19384 | Class 347 | Larger principal insertions with a nonzero fast angular label | [07](#c07) · [08](#c08) · [09](#c09) |
| 19385–19443 | Class 348 | Finite transverse Fourier support and arbitrarily slow power convergence to a layer | [07](#c07) · [08](#c08) · [09](#c09) |
| 19444–19494 | Class 349 | Fixed relative nonseparable angular profiles with a common closed tempo mean | [08](#c08) · [09](#c09) |
| 19495–19506 | Class 350 | Two-angle perturbations with logarithmically separated carriers | [07](#c07) · [08](#c08) · [09](#c09) |

</details>

<details>
<summary>Classes 351–400 and their remarks</summary>

| Ledger lines | Entry | Source heading | Cluster |
| --- | --- | --- | --- |
| 19507–19524 | Class 351 | Arbitrary principal insertions of size $d^{2/3}$ up to a logarithm | [07](#c07) · [08](#c08) · [09](#c09) |
| 19525–19534 | Remark 080 | The cost of the first weak division after angular reduction | [07](#c07) · [08](#c08) |
| 19535–19599 | Class 352 | The fixed unmatched tensor through $16.40\pi^2$ uniformly in amplitude | [11](#c11) |
| 19600–19680 | Class 353 | Arbitrary inverse-logarithmic insertions over a nonseparable angular reference | [07](#c07) · [08](#c08) |
| 19681–19797 | Class 354 | Fixed small arbitrary principal insertions at a fixed angular scale | [07](#c07) · [08](#c08) · [09](#c09) |
| 19798–19848 | Class 355 | Arbitrary prescribed two-angle fast tempos at fixed carrier ratios | [09](#c09) |
| 19849–19856 | Remark 081 | Which comparisons can keep the whole axial momentum line | [07](#c07) · [08](#c08) |
| 19857–19907 | Class 356 | The fixed unmatched tensor through $16.60\pi^2$ uniformly in amplitude | [11](#c11) |
| 19908–19988 | Class 357 | Slow waveform changes protected by an oblique fast symmetry | [09](#c09) |
| 19989–20026 | Class 358 | Phase-modulated fast harmonics with a higher-order slow return | [09](#c09) |
| 20027–20070 | Class 359 | Continuous fast symmetry and slow phase modulation | [09](#c09) |
| 20071–20118 | Class 360 | Exact principal compensation for an arbitrary inner tempo | [09](#c09) |
| 20119–20132 | Remark 082 | How the fast symmetry controls ordinary Fourier shifts | [09](#c09) · [08](#c08) |
| 20133–20181 | Class 361 | Longer energy windows for the fixed unmatched tensor | [11](#c11) |
| 20182–20264 | Class 362 | Small order-$d$ slow terms and fixed nonlinear phase modulation at fixed carrier ratios | [09](#c09) |
| 20265–20305 | Class 363 | Full order-$d$ insertions and uncompensated nested tempos at fixed carrier ratios | [09](#c09) |
| 20306–20388 | Class 364 | Moving fast cell diffeomorphisms with a frozen Jacobian | [09](#c09) |
| 20389–20447 | Class 365 | Fixed nonlinear phase changes and transported angular cells | [09](#c09) |
| 20448–20512 | Class 366 | Higher-rank fast characters with carrier-order affine winding | [09](#c09) |
| 20513–20522 | Remark 083 | Keeping the large weak comparison ahead of the narrowing collars | [09](#c09) · [08](#c08) |
| 20523–20592 | Class 367 | The fixed unmatched tensor through $16.80\pi^2$ uniformly in amplitude | [11](#c11) |
| 20593–20680 | Class 368 | Arbitrary slowly varying fast-angular tempos at sublinear carrier ratios | [09](#c09) |
| 20681–20730 | Class 369 | Fixed nonlinear phases on arbitrarily many fast carriers | [09](#c09) |
| 20731–20795 | Class 370 | Independently phase-modulated multi-frequency tempos at fixed ratios | [09](#c09) |
| 20796–20906 | Class 371 | Slowly changing longitudinal layer shapes with an exact physical action | [09](#c09) |
| 20907–20948 | Class 372 | Uncompensated moving fast cells with a scale-uniform transverse derivative | [09](#c09) |
| 20949–21027 | Class 373 | Common angular actions with prescribed slow spatial shape changes | [09](#c09) |
| 21028–21094 | Class 374 | Common separated actions in all three fast directions | [09](#c09) |
| 21095–21104 | Remark 084 | Which slow waveform changes leave a usable leading comparison | [09](#c09) · [08](#c08) |
| 21105–21200 | Class 375 | The fixed unmatched tensor through $17.00\pi^2$ uniformly in amplitude | [11](#c11) |
| 21201–21247 | Class 376 | Independent slow axial and transverse fast phases in a high-contrast tempo | [09](#c09) |
| 21248–21322 | Class 377 | Exact longitudinal actions on several fast carriers with slow shape changes | [09](#c09) |
| 21323–21379 | Class 378 | Joint slow axial and longitudinal changes of an exact optical action | [09](#c09) |
| 21380–21492 | Class 379 | Arbitrary transverse slow shape changes with a centered optical connection | [09](#c09) |
| 21493–21569 | Class 380 | Separated fast cells with a common characteristic surface | [09](#c09) |
| 21570–21603 | Remark 085 | Rigidity of the common shell for near-layer separated rows | [09](#c09) · [08](#c08) |
| 21604–21696 | Class 381 | Joint optical shape changes with a small oscillatory mean connection | [09](#c09) |
| 21697–21780 | Class 382 | The fixed unmatched tensor through $17.20\pi^2$ uniformly in amplitude | [11](#c11) |
| 21781–21916 | Class 383 | Moving weighted layers with moment-matched mixed coefficients | [09](#c09) |
| 21917–21961 | Class 384 | Large optical connections on an intermediate transverse carrier | [09](#c09) |
| 21962–22081 | Class 385 | Many longitudinal carriers with arbitrary slow optical shape changes and real drift | [09](#c09) |
| 22082–22118 | Class 386 | Conditional optical actions with intermediate longitudinal carriers | [09](#c09) |
| 22119–22185 | Class 387 | Intermediate carriers with a joint, rather than conditional, centered connection | [09](#c09) |
| 22186–22237 | Class 388 | Arbitrary even fast angular drift with a constant conditional mean | [09](#c09) |
| 22238–22333 | Class 389 | Arbitrarily large optical connections at an intermediate longitude scale | [09](#c09) |
| 22334–22400 | Class 390 | Transverse winding with an exactly centered real shear | [09](#c09) |
| 22401–22412 | Remark 086 | The optical mean test can be made at the axial root | [09](#c09) · [08](#c08) |
| 22413–22532 | Class 391 | The fixed unmatched tensor through $17.30\pi^2$ uniformly in amplitude | [11](#c11) |
| 22533–22631 | Class 392 | Order-one fast-angular mixed slopes with an exact axial entry | [09](#c09) |
| 22632–22685 | Class 393 | Order-one phase-modulated slopes at fixed carrier ratios | [09](#c09) |
| 22686–22803 | Class 394 | Nonconstant mean drifts in a commuting marked frame | [09](#c09) |
| 22804–22849 | Class 395 | Angular-dependent fast axial tilt with a matched longitudinal derivative | [09](#c09) |
| 22850–22911 | Class 396 | Unmatched fast axial tilt up to the two-thirds carrier scale | [09](#c09) |
| 22912–23000 | Class 397 | Fast drift without reflection symmetry | [09](#c09) |
| 23001–23027 | Class 398 | Parity-free angular drift with nonconstant mean axial and longitudinal drifts | [09](#c09) |
| 23028–23042 | Remark 087 | Mean drifts, fast slope moments, and the remaining fixed-ratio obstruction | [09](#c09) · [08](#c08) |
| 23043–23115 | Class 399 | The fixed unmatched tensor through $17.45005\pi^2$ uniformly in amplitude | [11](#c11) |
| 23116–23252 | Class 400 | Unmatched fast axial tilt with a common quadratic optical mean | [09](#c09) |

</details>

<details>
<summary>Classes 401–450 and their remarks</summary>

| Ledger lines | Entry | Source heading | Cluster |
| --- | --- | --- | --- |
| 23253–23327 | Class 401 | A common cubic root mean for unmatched tilt up to the four-fifths scale | [09](#c09) |
| 23328–23441 | Class 402 | Three temporal moments for unmatched tilt up to the five-sixths scale | [09](#c09) |
| 23442–23506 | Class 403 | Varying time-harmonic amplitudes with finitely many common optical moments | [09](#c09) |
| 23507–23570 | Class 404 | Independently modulated commensurate tones at every sublinear carrier power | [09](#c09) |
| 23571–23630 | Class 405 | Fixed ratios with independent time and angular carrier vectors | [09](#c09) |
| 23631–23680 | Remark 088 | When finite moment matching stops at a fixed carrier ratio | [09](#c09) · [08](#c08) |
| 23681–23819 | Class 406 | The fixed unmatched tensor through $17.65005\pi^2$ uniformly in amplitude | [11](#c11) |
| 23820–23919 | Class 407 | Changing shapes with one exact traveling fast action at fixed ratios | [09](#c09) |
| 23920–23968 | Class 408 | A traveling temporal action over an arbitrary-contrast angular layer | [09](#c09) |
| 23969–24021 | Class 409 | An independently prescribed inner clock at fixed carrier ratios | [09](#c09) |
| 24022–24149 | Class 410 | Oblique fast waves with independent mixed and conformal amplitudes | [09](#c09) |
| 24150–24232 | Class 411 | Fixed angular ratios with a scale-dependent commensurate time carrier | [09](#c09) |
| 24233–24263 | Class 412 | Commensurate time tones with strong angular beats | [09](#c09) |
| 24264–24271 | Remark 089 | Traveling actions and two ways to resolve a time resonance | [09](#c09) · [08](#c08) |
| 24272–24370 | Class 413 | The fixed unmatched tensor through $17.70005\pi^2$ uniformly in amplitude | [11](#c11) |
| 24371–24385 | Class 414 | The fixed unmatched tensor through $24.70005\pi^2$ for $\vert \eta\vert \le.10$ | [11](#c11) |
| 24386–24458 | Class 415 | Independent changes of the temporal and longitudinal actions | [09](#c09) |
| 24459–24537 | Class 416 | Fixed angular ratios without an upper bound on the time carriers | [09](#c09) |
| 24538–24565 | Class 417 | Short time relations compatible with the phase character | [09](#c09) |
| 24566–24610 | Class 418 | Exact temporal orbit actions with unrestricted integer relations | [09](#c09) |
| 24611–24675 | Class 419 | A nonstationary leading temporal root normalized by its exact physical average | [09](#c09) |
| 24676–24702 | Class 420 | Oblique traveling media with a genuinely slow leading root | [09](#c09) |
| 24703–24726 | Class 421 | Arbitrary time carriers with no temporal action law | [09](#c09) |
| 24727–24734 | Remark 090 | Exact time averages with changing longitudinal layers | [09](#c09) · [08](#c08) |
| 24735–24819 | Class 422 | The fixed unmatched tensor through $17.80005\pi^2$ uniformly in amplitude | [11](#c11) |
| 24820–24878 | Class 423 | A nonstationary time root with genuinely rapid angular coefficients | [09](#c09) |
| 24879–24944 | Class 424 | A common virtual time law with a varying physical orbit mean | [09](#c09) |
| 24945–24987 | Class 425 | Simultaneously approximate longitudinal and temporal actions | [09](#c09) |
| 24988–25073 | Class 426 | A global slow-root gauge admitting rapidly varying angular insertions | [09](#c09) |
| 25074–25112 | Class 427 | Slow temporal root gauges with balanced physical angular scales | [09](#c09) |
| 25113–25182 | Class 428 | An exact nonstationary temporal speed over genuine rapid angular layers | [09](#c09) |
| 25183–25215 | Remark 091 | The cost of a slow time gauge on a rapid angular hop | [09](#c09) · [08](#c08) |
| 25216–25294 | Class 429 | The fixed unmatched tensor through $17.90005\pi^2$ uniformly in amplitude | [11](#c11) |
| 25295–25359 | Class 430 | A varying real transverse drift over an unshifted fast angular insertion | [09](#c09) |
| 25360–25444 | Class 431 | A joint longitudinal action with a larger conditional defect | [09](#c09) |
| 25445–25480 | Class 432 | Nonseparable angular defects without reflection at an intermediate scale | [09](#c09) |
| 25481–25521 | Class 433 | A free oscillatory angular drift in the joint-action class | [09](#c09) |
| 25522–25600 | Class 434 | A nonconstant slow root with fast angular coefficients on ultrarapid time shifts | [09](#c09) |
| 25601–25608 | Remark 092 | Joint action averaging and unshifted rapid coefficients | [09](#c09) · [08](#c08) |
| 25609–25677 | Class 435 | The fixed unmatched tensor through $17.95001\pi^2$ uniformly in amplitude | [11](#c11) |
| 25678–25777 | Class 436 | Joint optical actions with several separated longitude scales | [09](#c09) |
| 25778–25888 | Class 437 | Several intermediate longitudinal frequencies with weighted action bounds | [09](#c09) |
| 25889–25922 | Class 438 | Profile-dependent Fourier divisors at Liouville limits | [09](#c09) |
| 25923–25985 | Class 439 | An order-one intermediate longitude clock with chirped rapid optical coefficients | [09](#c09) |
| 25986–26049 | Class 440 | An unshifted active layer over an independently prescribed longitudinal stretch | [09](#c09) |
| 26050–26077 | Remark 093 | Unshifted rapid longitude layers after an intermediate coordinate change | [09](#c09) · [08](#c08) |
| 26078–26113 | Class 441 | The fixed unmatched tensor through $18.00005\pi^2$ uniformly in amplitude | [11](#c11) |
| 26114–26200 | Class 442 | Independently prescribed fixed-contrast unshifted rapid layers | [09](#c09) |
| 26201–26254 | Class 443 | An order-one intermediate angular drift on the unshifted layer | [09](#c09) |
| 26255–26288 | Class 444 | Fixed modal phases in the independently prescribed optical layer and stretch | [09](#c09) |
| 26289–26332 | Class 445 | Several independent fixed-contrast intermediate longitude frequencies | [09](#c09) |
| 26333–26355 | Remark 094 | A nonzero ordinary connection for changing medium phases | [09](#c09) · [08](#c08) |
| 26356–26452 | Class 446 | The fixed unmatched tensor through $18.01005\pi^2$ uniformly in amplitude | [11](#c11) |
| 26453–26463 | Remark 095 | A finite-Fourier fixed-contrast example without a common longitude mirror | [09](#c09) · [08](#c08) |
| 26464–26554 | Class 447 | Fixed-contrast unshifted layers at polynomially separated scales | [09](#c09) |
| 26555–26627 | Class 448 | Mixed compensation for arbitrary changing longitude phases | [09](#c09) |
| 26628–26680 | Class 449 | Moving slow phases with finitely many balanced phase moments | [09](#c09) |
| 26681–26770 | Class 450 | Curved ordinary connections on separate intermediate time carriers | [09](#c09) |
| 26771–26805 | Remark 096 | Combining the scale gains and locating the remaining slow curvature | [09](#c09) · [08](#c08) |

</details>

<details>
<summary>Classes 451–500 and their remarks</summary>

| Ledger lines | Entry | Source heading | Cluster |
| --- | --- | --- | --- |
| 26806–26862 | Class 451 | The fixed unmatched tensor through $18.03005\pi^2$ uniformly in amplitude | [11](#c11) |
| 26863–26928 | Class 452 | Commensurate longitudinal layers with an exact physical optical law | [09](#c09) |
| 26929–27001 | Class 453 | Uncompensated slow curvature of size $N^{-1}$ after fixed-contrast optical preparation | [09](#c09) |
| 27002–27063 | Class 454 | Mixed compensation with a nonconstant transverse modulation | [09](#c09) |
| 27064–27100 | Class 455 | Small curved ordinary means on the exact commensurate circle | [09](#c09) |
| 27101–27174 | Remark 097 | Uniform obstruction to static quadratic matching on the full real characteristic | [09](#c09) · [08](#c08) |
| 27175–27236 | Class 456 | Longer energy windows for the fixed unmatched tensor | [11](#c11) |
| 27237–27347 | Class 457 | Arbitrary slow medium curvature using the longitudinal root first | [09](#c09) |
| 27348–27374 | Class 458 | Full slow curvature at polynomial and exactly commensurate longitude ratios | [09](#c09) |
| 27375–27404 | Class 459 | Nonstationary longitudinal actions above the $N^{-1}$ scale | [09](#c09) |
| 27405–27564 | Class 460 | Fixed uncompensated slow curvature with stronger transverse diffusion | [09](#c09) |
| 27565–27588 | Remark 098 | A finite-probe compensation bound for bounded tensors under changing tilt | [09](#c09) · [08](#c08) |
| 27589–27664 | Class 461 | The fixed unmatched tensor through $18.0500005\pi^2$ uniformly in amplitude | [11](#c11) |
| 27665–27794 | Class 462 | Approximate optical laws and matrix perturbations on the exact longitude orbit | [09](#c09) |
| 27795–27883 | Class 463 | Independent longitude carriers with inverse-logarithmic matrix perturbations | [09](#c09) · [08](#c08) |
| 27884–27914 | Class 464 | Independent intermediate longitude carriers with larger action and matrix defects | [09](#c09) · [08](#c08) |
| 27915–28003 | Class 465 | The fixed unmatched tensor through $18.05005\pi^2$ uniformly in amplitude | [11](#c11) · [08](#c08) |
| 28004–28012 | Remark 099 | Toward defects of fixed size | [09](#c09) · [08](#c08) |
| 28013–28149 | Class 466 | Fixed small optical and matrix defects on a commensurate longitude orbit | [09](#c09) · [08](#c08) |
| 28150–28296 | Class 467 | Slow longitudinal stretch and fixed mixed drifts | [09](#c09) · [08](#c08) |
| 28297–28386 | Class 468 | The fixed unmatched tensor through $18.0600001\pi^2$ uniformly in amplitude | [11](#c11) · [08](#c08) |
| 28387–28444 | Class 469 | Fixed small defects at independent longitude ratios | [09](#c09) · [08](#c08) |
| 28445–28603 | Class 470 | Fixed small matrix and action defects near a short longitude resonance | [09](#c09) · [08](#c08) |
| 28604–28703 | Class 471 | Order-one slow variation of the optical mass | [09](#c09) · [08](#c08) |
| 28704–28784 | Class 472 | The fixed unmatched tensor through $27.20\pi^2$ for $\vert \eta\vert \le.10$ | [11](#c11) |
| 28785–28892 | Remark 100 | Status and proof plan after Class 472 | [Overview](#setup) |
| 28893–29033 | Class 473 | Carrier-uniform matrix perturbations of a nonhomothetic layered tensor | [07](#c07) |
| 29034–29154 | Class 474 | The fixed unmatched tensor through $40\pi^2$ at amplitude $1/10$ | [11](#c11) |
| 29155–29196 | Remark 101 | Exact response of the signed exterior at large axial momentum | [04](#c04) · [05](#c05) · [14](#c14) |
| 29197–29326 | Class 475 | Layered comparison with arbitrary smooth longitude and oblique lattice directions | [07](#c07) |
| 29327–29416 | Class 476 | Measurable longitudinal coefficients by exact flux factorization | [07](#c07) |
| 29417–29523 | Class 477 | The unmatched tensor at amplitude $1/2$ through $42.00\pi^2$ | [11](#c11) |
| 29524–29545 | Remark 102 | The exact exterior response up to the turning region | [04](#c04) · [05](#c05) · [14](#c14) |
| 29546–29592 | Remark 103 | Class 477 endpoint margins and possible flat pairs | [11](#c11) · [14](#c14) |
| 29593–29714 | Class 478 | Fixed-size rapidly varying principal terms with smaller unrestricted defects | [07](#c07) |
| 29715–29873 | Class 479 | Arbitrary measurable scalar contrast with a small matrix insertion | [07](#c07) |
| 29874–30012 | Class 480 | General principal matrices controlled by their optical average and primitive | [07](#c07) |
| 30013–30090 | Class 481 | The fixed unmatched tensor at amplitude $.99$ through $20.80\pi^2$ | [11](#c11) |
| 30091–30170 | Class 482 | Order-one matrix oscillations at rapid horizontal and longitudinal frequencies | [07](#c07) |
| 30171–30233 | Class 483 | Optical balancing in longitudinally moving horizontal coordinates | [07](#c07) · [08](#c08) |
| 30234–30350 | Class 484 | A nonlinear horizontal canonical comparison for the optical mean | [07](#c07) · [08](#c08) |
| 30351–30401 | Remark 104 | Which optical means can occur and an obstruction to flattening them | [07](#c07) · [08](#c08) |
| 30402–30517 | Remark 105 | Exact Fourier restrictions for the Class 477 tensor | [14](#c14) · [11](#c11) · [04](#c04) |
| 30518–30571 | Class 485 | A wider high-contrast window for the fixed unmatched tensor | [11](#c11) |
| 30572–30620 | Class 486 | Separated horizontal operators with bounded weak divergence terms | [03](#c03) |
| 30621–30697 | Class 487 | Curved horizontal operators with closed mixed flux | [03](#c03) |
| 30698–30900 | Class 488 | A weak product comparison with arbitrary isometric return | [03](#c03) · [02](#c02) |
| 30901–30951 | Class 489 | Weak product comparison with curved interface measures | [03](#c03) |
| 30952–30988 | Remark 106 | Positive normal factors can produce arbitrary nonreal period phases | [12](#c12) |
| 30989–31031 | Remark 107 | Algebraic multiplier count in a boundary half-plane | [12](#c12) |
| 31032–31147 | Remark 108 | Oblique angular phase tests for the literal Class 477 tensor | [14](#c14) · [11](#c11) · [04](#c04) |
| 31148–31194 | Class 490 | A larger high-contrast window near amplitude $.99$ | [11](#c11) |
| 31195–31288 | Class 491 | A common longitudinal conductivity with bounded variation | [03](#c03) |
| 31289–31369 | Remark 109 | High-energy axial estimates for the literal Class 477 tensor | [04](#c04) · [05](#c05) · [14](#c14) |
| 31370–31527 | Class 492 | Bounded-variation longitudinal scales with an isometric return | [03](#c03) · [02](#c02) |
| 31528–31603 | Class 493 | Critical longitudinal shift moduli in the product-return comparison | [03](#c03) |
| 31604–31820 | Class 494 | Measurable longitudinal scales with angularly localized couplings | [03](#c03) |
| 31821–31898 | Remark 110 | A shrinking high-energy shell and the coupled simple-turn connection for Class 477 | [04](#c04) · [05](#c05) · [14](#c14) |
| 31899–31940 | Class 495 | The unmatched tensor at amplitude $.99$ through $23.70\pi^2$ | [11](#c11) |
| 31941–31997 | Class 496 | A logarithmic longitudinal shift allowance | [03](#c03) |
| 31998–32005 | Class 497 | The amplitude interval of Class 495 through $23.70\pi^2$ | [11](#c11) |
| 32006–32087 | Remark 111 | Shallow-well returns and high-energy Schur rank for the literal Class 477 tensor | [04](#c04) · [05](#c05) · [14](#c14) |
| 32088–32185 | Class 498 | Arbitrary measurable common conductivity and scalar interface measures | [03](#c03) |
| 32186–32288 | Class 499 | Arbitrary common conductivity with weak vertical and horizontal fluxes | [03](#c03) |
| 32289–32355 | Class 500 | Arbitrary longitudinal fluxes in phase-separated angular sectors | [03](#c03) |

</details>

<details>
<summary>Classes 501–550 and their remarks</summary>

| Ledger lines | Entry | Source heading | Cluster |
| --- | --- | --- | --- |
| 32356–32489 | Class 501 | Arbitrary roughness away from the support of the weak normal field | [03](#c03) |
| 32490–32598 | Class 502 | Independent measurable profiles for commuting transverse operators | [03](#c03) |
| 32599–32628 | Class 503 | Adaptive axial cutoffs for the unmatched tensor | [11](#c11) |
| 32629–32671 | Class 504 | Direction-dependent angular decay for independent longitudinal profiles | [03](#c03) |
| 32672–32777 | Class 505 | Returns that are nearly periodic on the active angular modes | [03](#c03) |
| 32778–32948 | Class 506 | Finite-Fourier longitudinal shears outside the marked commuting comparison | [02](#c02) · [03](#c03) |
| 32949–33002 | Class 507 | Cyclic rational shears outside every affine longitudinal commuting comparison | [02](#c02) · [03](#c03) |
| 33003–33105 | Class 508 | Trace-class reattachment through a separated longitudinal pencil | [12](#c12) · [03](#c03) |
| 33106–33137 | Class 509 | A wider certified window for the unmatched amplitude interval | [11](#c11) · [03](#c03) |
| 33138–33169 | Class 510 | Weak longitudinal derivatives in trace-class reattachment | [12](#c12) · [03](#c03) |
| 33170–33388 | Remark 112 | High-energy phase tests for the exact Class 477 tensor | [14](#c14) · [11](#c11) · [04](#c04) |
| 33389–33495 | Class 511 | Noncommuting principal blocks with angularly smoothing principal couplings | [12](#c12) · [03](#c03) |
| 33496–33570 | Class 512 | Reflected angular blocks of unbounded dimension with coupled principal forms | [12](#c12) · [03](#c03) |
| 33571–33708 | Class 513 | Finite-Fourier tensors with no local commuting optical foliation | [07](#c07) · [02](#c02) · [03](#c03) |
| 33709–33792 | Class 514 | A polynomial angular reserve for noncommuting blocks near a common scalar principal profile | [12](#c12) · [03](#c03) |
| 33793–33857 | Class 515 | Defects with a factored cross map over a local reflected reference | [12](#c12) |
| 33858–33884 | Class 516 | Intrinsic noncommutation within the exact antiperiodic comparison | [06](#c06) · [14](#c14) |
| 33885–33931 | Class 517 | An annular average that reduces the angular reserve | [12](#c12) · [03](#c03) |
| 33932–33968 | Class 518 | Further certified energies for the unmatched amplitude interval | [11](#c11) |
| 33969–33983 | Class 519 | The unmatched amplitude interval through $28\pi^2$ | [11](#c11) |
| 33984–34194 | Remark 113 | One periodic gauge removes high-energy quadratic maxima in Class 477 | [04](#c04) · [05](#c05) · [14](#c14) |
| 34195–34277 | Class 520 | Sharp antiperiodic Möbius sign bound and recentered flat circle transports | [06](#c06) |
| 34278–34365 | Class 521 | Local scalar seam layers over a noncommuting reflected interior | [12](#c12) |
| 34366–34460 | Class 522 | Smooth reflection-breaking scalar modulation in a product collar | [12](#c12) |
| 34461–34553 | Class 523 | Optical-action-matched anisotropic changes in one longitudinal collar | [12](#c12) |
| 34554–34678 | Class 524 | Non-Möbius phase alignment beyond the sharp disk radius | [06](#c06) |
| 34679–34731 | Class 525 | A variable separated collar for local reflection-breaking defects | [12](#c12) |
| 34732–34765 | Class 526 | A small increase of optical action in the modified collar | [12](#c12) |
| 34766–34799 | Class 527 | Higher certified energies for the unmatched amplitude interval | [11](#c11) |
| 34800–34891 | Class 528 | Both signs of optical-action change in one anisotropic collar | [12](#c12) |
| 34892–35035 | Class 529 | Weak vertical derivatives in a local variable collar | [12](#c12) |
| 35036–35098 | Class 530 | Independent optical-action changes in both end collars | [12](#c12) |
| 35099–35223 | Class 531 | An explicit common antiperiodic reparametrization through radius $0.84$ | [06](#c06) |
| 35224–35318 | Class 532 | A larger certified radius and explicit complex disk parameters | [06](#c06) |
| 35319–35398 | Remark 114 | Proof strategies, obstructions, and how to apply the results through Class 532 | [Overview](#setup) |
| 35399–35429 | Remark 115 | Additional application tests omitted from the strategy guide | [Overview](#setup) |
| 35430–35482 | Remark 116 | Plan for the next rounds, ordered by estimated difficulty | [Overview](#setup) |
| 35483–35771 | Class 533 | Optimal single sign phase above $40\pi^2$ for the fixed unmatched tensor | [11](#c11) · [14](#c14) |
| 35772–35852 | Class 534 | The exact closed-sign threshold for a rotating finite-Fourier tensor | [06](#c06) |
| 35853–35919 | Class 535 | An optimal switching interval for two fixed neutral phases | [11](#c11) |
| 35920–35979 | Class 536 | Variable optical end caps in the two-collar comparison | [12](#c12) |
| 35980–36216 | Class 537 | Connected phase-gap extension for the fixed tensor at amplitude $1/10$ | [11](#c11) |
| 36217–36266 | Class 538 | Exact preservation of both neutral plane-wave families with moving mixed entries | [11](#c11) · [14](#c14) |
| 36267–36313 | Class 539 | A finite-dimensional joint differential system excludes a flat energy | [14](#c14) · [16](#c16) |
| 36314–36373 | Remark 117 | Why the differential symmetry test does not resolve the general conjecture | [14](#c14) |
| 36374–36507 | Remark 118 | A mixed finite-Fourier family in which to look for a counterexample | [16](#c16) · [11](#c11) |
| 36508–36605 | Class 540 | Half-period comparison for strongly mixed tensors | [01](#c01) |
| 36606–36670 | Class 541 | A single symmetry with a finite-multiplicity boundary spectrum | [14](#c14) · [16](#c16) |
| 36671–36694 | Remark 119 | A boundary criterion that permits two signs in the cross map | [12](#c12) |
| 36695–36828 | Remark 120 | A bounded-height Schur hierarchy at real kernels and an algebraic route to the full conjecture | [14](#c14) · [11](#c11) |
| 36829–37033 | Remark 121 | Alternative tests for the fixed $A_\eta$ path | [14](#c14) · [11](#c11) |
| 37034–37122 | Remark 122 | What is established through Class 541 and a plan for the full finite-Fourier conjecture | [Overview](#setup) |
| 37123–37272 | Class 542 | Arithmetic crossings at the prescribed tensor and a quantitative estimate in axial scale | [11](#c11) · [14](#c14) |
| 37273–37338 | Class 543 | Finite tangential Cauchy data on a fixed cut for coupled three-dimensional tensors | [16](#c16) · [12](#c12) · [11](#c11) |
| 37339–37382 | Class 544 | Two independent angular harmonics and an invariant space of four modes | [03](#c03) · [11](#c11) |
| 37383–37440 | Class 545 | Sharp axial-scale averaging for an arbitrary transverse matrix depending on the axial coordinate | [13](#c13) · [14](#c14) |
| 37441–37458 | Class 546 | A directed interval at the prescribed tensor around $288\pi^2$ | [11](#c11) |
| 37459–37555 | Remark 123 | What high axial kinetic energy is forced at a prescribed coefficient | [14](#c14) |
| 37556–37584 | Remark 124 | What a fixed set of coordinate cuts detects, including unequal half-cells | [16](#c16) · [12](#c12) |
| 37585–37627 | Class 547 | A fixed phase witness for large Fourier displacements with solenoidal coefficients | [10](#c10) · [11](#c11) |
| 37628–37693 | Class 548 | Real phase motion when short sums of Fourier frequencies stay separated | [10](#c10) · [11](#c11) |
| 37694–37733 | Remark 125 | A phase-motion test at a fixed real phase, including the original benchmark | [06](#c06) · [14](#c14) |
| 37734–37746 | Remark 126 | Counting phase witnesses from transmission across several cells | [16](#c16) · [12](#c12) |
| 37747–37783 | Class 549 | Four times the real-phase energy window for separated Fourier shifts | [10](#c10) · [11](#c11) |
| 37784–37812 | Class 550 | Short axial Fourier shifts accompanied by large tangential displacements | [10](#c10) |
| 37813–37922 | Remark 127 | How much axial Fourier mass can remain at the crossings of $A_{1/10}$? | [14](#c14) |
| 37923–37962 | Remark 128 | Which mass estimates survive a change of the angular coefficients? | [14](#c14) |

</details>

<details>
<summary>Classes 551–577 and their remarks</summary>

| Ledger lines | Entry | Source heading | Cluster |
| --- | --- | --- | --- |
| 37963–38014 | Class 551 | A lattice reconstructed from short Fourier sums extends the comparison above its first shell | [10](#c10) |
| 38015–38033 | Class 552 | Arbitrary mixed entries when short paths have a common missing direction | [10](#c10) |
| 38034–38065 | Class 553 | A periodic weight and an antisymmetric flux estimate for mixed entries | [10](#c10) |
| 38066–38158 | Remark 129 | At the prescribed $A_{1/10}$, detuning the angular phase gives a sharp $E^{3/16}$ axial scale | [14](#c14) |
| 38159–38218 | Class 554 | A quadratic window for arbitrary mixed tensors with three primitive oblique carriers | [10](#c10) |
| 38219–38248 | Class 555 | Strong mixed entries with a half-period sign change, and the effect of its first failure | [10](#c10) |
| 38249–38323 | Remark 130 | What angular current can and cannot do at the literal tensor | [14](#c14) |
| 38324–38354 | Class 556 | A real phase removes the odd-return loss for an arbitrary mixed column over a slow tangential metric | [10](#c10) |
| 38355–38417 | Class 557 | A larger window when the tangential metric also oscillates on the fast scale | [10](#c10) |
| 38418–38457 | Class 558 | Counting the individual angular eigenvalues when one tangential entry varies rapidly | [10](#c10) |
| 38458–38517 | Remark 131 | The turning-plane scale for the prescribed tensor and a family that attains it | [14](#c14) |
| 38518–38537 | Class 559 | One imaginary height for every axial Fourier slice | [10](#c10) · [04](#c04) |
| 38538–38549 | Class 560 | Removing logarithms from the windows of Classes 557 and 558 | [10](#c10) |
| 38550–38567 | Class 561 | A quadratic window from the residues of fast Fourier frequencies | [10](#c10) · [04](#c04) |
| 38568–38607 | Class 562 | A quadratic window from translations of a one-dimensional angular operator | [10](#c10) · [04](#c04) |
| 38608–38696 | Remark 132 | How far an exact eigenfunction of the prescribed tensor must extend in angular Fourier momentum | [14](#c14) |
| 38697–38738 | Class 563 | Counting the angular spectrum with both slow variables present | [10](#c10) · [04](#c04) |
| 38739–38777 | Class 564 | Quadratic windows when the fast angular operator changes with both slow coordinates | [10](#c10) |
| 38778–38829 | Class 565 | A quadratic window with a nonzero frozen mixed current | [10](#c10) · [04](#c04) |
| 38830–38860 | Class 566 | Finite separation of the tangential and mixed harmonics | [10](#c10) · [04](#c04) |
| 38861–38911 | Remark 133 | Full-depth Fourier propagation for the prescribed tensor at a detuned real axial phase | [14](#c14) |
| 38912–38958 | Class 567 | Testing each slow Fourier mode only at its own resonance | [10](#c10) |
| 38959–39015 | Class 568 | Three active slow directions in one finite-Fourier tensor | [10](#c10) |
| 39016–39031 | Class 569 | A quadratic window with a slow change of transverse speed | [10](#c10) |
| 39032–39079 | Class 570 | Cancellation of the low-order fast density coefficients | [10](#c10) |
| 39080–39122 | Class 571 | A finite-order resonance test with a real-phase gap | [10](#c10) · [11](#c11) |
| 39123–39180 | Remark 134 | Axial Fourier mass at a fixed real phase for $A_{1/10}$ | [14](#c14) |
| 39181–39267 | Class 572 | Shortest winding paths force two signs of high-energy phase velocity | [15](#c15) · [14](#c14) |
| 39268–39288 | Remark 135 | Comparing phase counts for arbitrary coefficients by wave propagation | [15](#c15) |
| 39289–39318 | Class 573 | Polynomial phase motion for every smooth tensor by the heat kernel | [15](#c15) |
| 39319–39332 | Class 574 | A fractional translation that rotates the fibre symmetry sectors | [02](#c02) · [06](#c06) · [14](#c14) |
| 39333–39347 | Remark 136 | A power bound for near-flat tensors in a finite coefficient box | [13](#c13) · [11](#c11) |
| 39348–39380 | Remark 137 | New certified intervals for the unchanged tensor $A_{1/10}$ | [11](#c11) |
| 39381–39409 | Remark 138 | Why the wave trace forces opposite slopes at distinct energies | [15](#c15) |
| 39410–39446 | Class 575 | One finite Fourier perturbation separates two prescribed phases throughout a bounded energy interval | [13](#c13) · [11](#c11) |
| 39447–39481 | Class 576 | A finite Fourier residual that detects an omitted energy and controls the whole eigenspace | [11](#c11) · [14](#c14) |
| 39482–39509 | Class 577 | A Bloch wave with the same spatial density on an open set of phases characterizes a volume-preserving change of flat coordinates | [02](#c02) · [14](#c14) |
| 39510–39538 | Remark 139 | An all-energy restriction on the eigenspaces of the unchanged tensor $A_{1/10}$ | [14](#c14) |
| 39539–39607 | Remark 140 | Every exact-energy wave has mass in every diagonal slab, with the exact minimum for every slab width | [14](#c14) |
| 39608–39635 | Remark 141 | Six verified phase gaps extend the connected interval for the fixed $A_{1/10}$ beyond $80\pi^2$ | [11](#c11) |
| 39636–39698 | Remark 142 | Curvature of the two balanced Bloch branches at the fixed $A_{1/10}$ | [14](#c14) |
| 39699–39740 | Remark 143 | A different all-energy test using both diagonal coordinates | [14](#c14) |
| 39741–39795 | Remark 144 | Propagating one nonzero Fourier coefficient to arbitrarily large axial frequency | [14](#c14) |
| 39796–39820 | Remark 145 | Extension at the single real phase $(\pi,\pi,\pi)$ | [11](#c11) |
| 39821–39871 | Remark 146 | How many cross-sections can lose a stationary Bloch wave? | [16](#c16) · [12](#c12) |
| 39872–39888 | Remark 147 | Three fibres of the prescribed tensor have no common nontrivial reducing subspace | [14](#c14) |
| 39889–39914 | Remark 148 | Algebraic independence and a positive Fredholm index forced by a rotating flat family | [14](#c14) |
| 39915–39933 | Remark 149 | A finite first-derivative test at a multiple Bloch eigenvalue | [14](#c14) |
| 39934–39980 | Remark 150 | Matching high-energy bounds for the two diagonal curvature responses | [14](#c14) |
| 39981–40018 | Remark 151 | Finite Fourier tensors with arbitrarily late resonances in the division argument | [10](#c10) · [07](#c07) · [14](#c14) |
| 40019–40037 | Remark 152 | Detecting a flat energy from the moments of one real phase segment | [15](#c15) · [11](#c11) |
| 40038–40068 | Remark 153 | Five overlapping real-phase certificates through $82.80\pi^2$ | [11](#c11) |
| 40069–40103 | Remark 154 | Removing two states exactly at a balanced crossing | [14](#c14) |
| 40104–40149 | Remark 155 | Dirichlet data of wave packets and the flux of all polynomially growing solutions | [16](#c16) · [12](#c12) |
| 40150–40210 | Remark 156 | The optimal axial lower bound for a pure balanced crossing at a prescribed energy | [14](#c14) |
| 40211–40249 | Remark 157 | Sharp high-energy growth and one-sided divergence of the reference-fibre threshold | [14](#c14) |
| 40250–40268 | Remark 158 | What two opposite phases can detect about a stationary wave | [14](#c14) |
| 40269–40324 | Remark 159 | Twenty-one real-phase certificates and their stability under perturbations | [11](#c11) |

</details>


