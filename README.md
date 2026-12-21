# Existence and uniqueness of the stochastic wave equation in d = 1 and 2 driven by a Lévy basis

**Lean 4 formalization of the past light-cone argument in Section 3** · [Paper DOI 10.1016/j.spa.2024.104479](https://doi.org/10.1016/j.spa.2024.104479)<br>
Juan J. Jiménez · Created with AI assistance

[Illustrated notes (PDF, 22 pages)](PLC.pdf) · [LaTeX](PLC.tex) · [Lean guide](LEAN_GUIDE.md) · [Certificate of formalization and review](REVIEW.md)

This repository accompanies Juan J. Jiménez,
[*Stochastic wave equation with heavy-tailed noise: Uniqueness of solutions and past light-cone property*](https://doi.org/10.1016/j.spa.2024.104479),
*Stochastic Processes and their Applications* **178** (2024), article 104479.
The result numbers follow [arXiv:2310.05907v2](https://arxiv.org/abs/2310.05907v2).

**Lean proves Theorems 3.1 and 3.3 in both dimensions** for the filtered
Poisson model below. No positive moment of the large jumps is required
for either theorem. The past light cone of a bounded observation region
meets only finitely many large jumps on a finite time interval. This is
what makes a local construction possible even when large jumps over all
of space have no first arrival.

## Results in the paper and the Lean library

Open [the main statements](WavePLC/Statements.lean) or run
[Guide.lean](Guide.lean). The theorem names in the table have the prefix
`WavePLC.SPA.`.

| Result | Formalization | Lean declaration |
| --- | --- | --- |
| Theorem 3.1(a) | Full existence and uniqueness on the line | [`theorem_3_1a`](WavePLC/Statements.lean#L42) |
| Theorem 3.1(b) | Full existence and uniqueness in the plane at the prescribed exponent | [`theorem_3_1b`](WavePLC/Statements.lean#L91) |
| Remark 3.2 | Restricted solution, stopped moments, uniqueness and agreement on the past light cone | [`remark_3_2_one`](WavePLC/Statements.lean#L62), [`remark_3_2_two`](WavePLC/Statements.lean#L127) |
| Theorem 3.3 | Full comparison under other stopping times in both dimensions | [`theorem_3_3_one`](WavePLC/Statements.lean#L73), [`theorem_3_3_two`](WavePLC/Statements.lean#L139) |
| Remark 3.4 | Conditional comparison with the solution of Theorem 2.5 | [`remark_3_4_one`](WavePLC/SpatialClock.lean#L164), [`remark_3_4_two`](WavePLC/SpatialClock.lean#L178) |

The independent construction of Section 2 is outside the formalization.
Remark 3.4 takes that solution and its stopped moment bounds as inputs,
with the paper's additional tail assumption. [Appendix A](PLC.pdf#page=17)
proves the stopping result needed from the paper's Lemma A.5 for this
basis and its truncations. The [proof audit](AUDIT.md) explains the
corrections to the manuscript and their effect on the statements.

## Theorem 3.1

Fix $T>0$ and a globally Lipschitz function $\sigma:\mathbb R\to\mathbb R$.
Let $\Lambda$ be a homogeneous pure-jump Lévy basis with deterministic drift
$b$ and Lévy measure $\nu$. On a filtered probability space satisfying
the usual conditions, the Poisson measure $J$ has intensity
$ds\,dy\,\nu(dz)$. Counts up to $s$ are measurable at time $s$. Counts on
disjoint future sets are jointly independent of the past. We compensate
the jumps of size at most one, as in [equation (1.3)](PLC.pdf#page=3).

The solution is a predictable field satisfying [equation (1.12)](PLC.pdf#page=4)
almost surely at each fixed $(t,x)$,

$$
u(t,x)=w(t,x)+\int_0^t\int_{\mathbb R^d}
G_{t-s}(x-y)\,\sigma(u(s,y))\,\Lambda(ds,dy).
$$

Here $G$ is the wave kernel with speed one. For $t>0$ the free wave is
$w(t,x)=(G_t*v_0)(x)+\partial_t(G_t*u_0)(x)$ and $w(0,x)=u_0(x)$.
The initial data are deterministic.

**Dimension one.** Take continuous $u_0$ and measurable, locally bounded
$v_0$. Every Lévy measure is allowed. The same solution satisfies the
stopped bound below for every finite $p\ge2$. The second moment bound
alone suffices for uniqueness.

**Dimension two.** Take $u_0\in C^1(\mathbb R^2)$ and
$v_0\in L^{q_0}_{\mathrm{loc}}(\mathbb R^2)$ for some $2<q_0\le\infty$.
Fix $0<p<2$ such that

$$
\int_{0<|z|\le1}|z|^p\,\nu(dz)<\infty,
\qquad
b=\int_{0<|z|\le1}z\,\nu(dz)\quad\text{if }p<1.
$$

Existence and uniqueness hold at this same $p$.

### The stopping times and the uniqueness class

For a bounded domain $D$ set $K^D(s)=\{y:\operatorname{dist}(y,D)\le T-s\}$.
For each integer $N\ge1$, the stopping time in [equation (B)](PLC.pdf#page=2) is

$$
\tau_N(D)=\inf\{s\in[0,T]:
J([0,s]\times K^D(0)\times\{|z|>N\})>0\},\qquad \inf\varnothing=\infty.
$$

These stopping times are nondecreasing and may coincide. Almost surely
they are eventually infinite. For each $D$ and $N$ we require

$$
\sup_{0\le t\le T,\ x\in\overline D}
\mathbb E\!\left[\mathbf 1_{\{t\le\tau_N(D)\}}|u(t,x)|^p\right]<\infty.
$$

**Uniqueness is up to modification.** For the same data, coefficient and
noise, $\mathbb P(u(t,x)=v(t,x))=1$ for every fixed $(t,x)$.
The exceptional set may depend on the point.

## Theorem 3.3

The other solution $v$ may use increasing stopping times $\eta_j$ tending
almost surely to infinity. For every $j\ge1$ and $R>0$ assume

$$
\sup_{0\le t\le T,\ |x|\le R}
\mathbb E\!\left[\mathbf 1_{\{t\le\eta_j\}}|v(t,x)|^p\right]<\infty.
$$

On the line one exponent $p\ge2$ suffices. In the plane use the prescribed
exponent of Theorem 3.1(b). Then $v$ is a modification of $u$.
The proof compares them up to the earlier of the two stopping times.
See [the comparison proof](PLC.pdf#page=16).

## Certificate of formalization and review

[Appendix B.3](PLC.pdf#page=22) and [the certificate](REVIEW.md) record
the verification of local proof snapshot `e10a3a41424b`. The fresh Lean kernel
replay passed. Lean, NanoDa and con-leche accepted the same proof export.
The [axiom audit](Audit.lean) found only `propext`, `Classical.choice`
and `Quot.sound`.

The [coverage table](PLC.pdf#page=19) cites 44 distinct Lean theorems.
Of 25 marked entries, **22 are covered, two are partial and one is
uncovered**. The two partial entries concern the precise constants in
factorial bounds. The uncovered entry is the general
Burkholder–Davis–Gundy inequality.

**The written proof and the Lean proof may differ.** Lean proves the
convolution estimate directly. The [Lean guide](LEAN_GUIDE.md) explains
the two routes. The [review record](REVIEW.md#blind-review-and-its-limits)
describes four separate GPT-6.3 Astra sessions, their inputs, objections
and limitations. This is a local verification and an AI-assisted source
review. No external institution has certified the result.

## Check the proofs

With [Elan](https://github.com/leanprover/elan) installed, run from the repository root.

```sh
lake exe cache get
sh scripts/verify.sh
```

This builds `WavePLC`, runs the axiom audit and checks the two worked
examples in [Guide.lean](Guide.lean). The [toolchain](lean-toolchain)
selects Lean 4.36.0. The [manifest](lake-manifest.json) pins Mathlib and
[LevyIntegration](https://github.com/JuanJimenez961/levy-integration-lean/tree/2ec8aeba8576a49f6a1e38d7976465952ac53681).

### Full protocol in Appendix B

The [verification instructions](LEAN_GUIDE.md#reproduce-the-verification)
include the pinned `lean-pkg` installation, stamp checks, independent
replay, export checks and the file hashes in [SHA256SUMS](SHA256SUMS).

## Citation

Please cite the [journal article](https://doi.org/10.1016/j.spa.2024.104479)
and identify the WavePLC revision you used. The [citation file](CITATION.cff)
includes the article metadata. The DOI belongs to the paper.
