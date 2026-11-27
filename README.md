# hadamard-transform-lean

Lean 4 + Mathlib proofs about the **Walsh–Hadamard transform** on $\{0,1\}^k$ ($n = 2^k$):
orthogonality, the fast butterfly factorization with its exact operation count, incoherence
(spreading of spikes), and **Paley's first construction** for orders that are not powers of two.

Every statement is proved by the Lean kernel with no `sorry`, no warnings, and
only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. All of them are in
[`WalshHadamard.lean`](WalshHadamard.lean).

**Classes.** `[L]`: new statement or construction, proved in Lean. `[L-known]`: Lean formalization of a known result (Sylvester 1867, Walsh 1923, Paley 1933). `example`: an instance that shows a phenomenon. All of them are kernel-checked: no `sorry`, no warnings, axioms within `propext`, `Classical.choice`, `Quot.sound`.

Notation: $H_{uv}=\prod_i s(u_i,v_i)$ with $s(a,b)=-1$ if $a\wedge b$ and $1$ otherwise, and
$(Hx)_u=\sum_v H_{uv}x_v$.

| Class | Statement | Lean name |
|-------|-----------|-----------|
| `[L-known]` | Orthogonality of the rows: $\sum_v H_{uv}H_{u'v} = 2^k\,[u=u']$ | `walsh_orth` |
| `[L-known]` | Involution up to scale: $H(Hx) = 2^k x$ | `hadamard_hadamard` |
| `[L-known]` | Parseval: $\sum_u (Hx)_u^2 = 2^k \sum_v x_v^2$, i.e. $H/\sqrt n$ is orthogonal | `parseval` |
| `[L-known]` | **Fast transform without the matrix.** One butterfly level ($x_0+x_1$, $x_0-x_1$) followed by two half-size transforms equals the dense transform | `fwht_eq_hadamard` |
| `[L-known]` | Exact cost: $k\,2^k$ additions/subtractions and **no multiplications** | `fwhtAdds_eq` |
| `[L-known]` | Strictly cheaper than the dense product with $\pm1$ entries, which takes $2^k(2^k-1)$ additions, for $k\ge 2$ | `fwht_lt_dense` |
| `[L-known]` | Incoherence: $\lvert(Hx)_u\rvert \le \sum_v \lvert x_v\rvert$ | `abs_hadamard_le` |
| `[L-known]` | A spike is spread perfectly: $\lvert(He_w)_u\rvert = 1$ for every $u$, so after normalization every coordinate is $1/\sqrt n$ | `hadamard_spike` |

## Paley I: Hadamard matrices of order $q+1$

[`Paley.lean`](Paley.lean). Let $\mathbb F_q$ be a finite field with $q\equiv3\pmod 4$, $\chi$ its quadratic
character, $Q_{ab}=\chi(a-b)$ the Jacobsthal matrix, and $S=\begin{pmatrix}0&\mathbf 1^\top\-\mathbf 1&Q\end{pmatrix}$
on $\{\infty\}\cup\mathbb F_q$.

| Class | Statement | Lean name |
|-------|-----------|-----------|
| `[L-known]` | Character sum: $\sum_c\chi(c)\chi(c+d)=-1$ for $d\ne0$ | `sum_chi_mul_chi_add` |
| `[L-known]` | $Q^\top=-Q$ (since $\chi(-1)=-1$), zero row sums, and $QQ^\top=qI-J$ | `jacobsthal_transpose`, `sum_chi_sub`, `jacobsthal_mul_transpose` |
| `[L-known]` | $S^\top=-S$ and $SS^\top=qI$ | `core_transpose`, `core_mul_transpose` |
| `[L-known]` | **Paley I**: $H=I+S$ has entries $\pm1$ and $HH^\top=(q+1)I$ | `paley_hadamard` |
| `example` | A Hadamard matrix of **order 12**, which is not a power of two (from $q=11$) | `hadamard_order_twelve` |

The Sylvester transform above only reaches orders $2^k$. Paley I gives orthogonal $\pm1$ transforms
for every order $q+1$ with $q\equiv 3\pmod 4$ a prime power: $4, 8, 12, 20, 24, 28, 32, 44, 48, \dots$

## The algebra of Walsh-diagonal codes ([`WalshCodeAlgebra.lean`](WalshCodeAlgebra.lean))

A **code** $c\in\mathbb R^{n}$ represents the operator $T_cx=2^{-k}H(c\odot Hx)$. It is applied in
$O(n\log n)$ additions and never stored as an $n\times n$ matrix.

| Class | Statement | Scope | Lean name |
|-------|-----------|-------|-----------|
| `[L]` | **Closed composition in code space**: $T_c\circ T_d=T_{c\odot d}$, $T_c+T_d=T_{c+d}$, $T_{\mathbf 1}=\mathrm{id}$. Composing costs $n$ products instead of a dense $n^3$ product | Operators diagonal in the Walsh basis. A general matrix is not in this class | `op_comp`, `op_add`, `op_one` |
| `[L-known]` | Walsh characters are the eigenvectors: $T_c\chi_w=c(w)\chi_w$ | Classical harmonic analysis on $(\mathbb Z/2)^k$ | `op_character` |
| `[L]` | **Exact norm from the code**: $\lVert T_cx\rVert^2\le(\max\lvert c\rvert)^2\lVert x\rVert^2$, with equality on a character | The Lipschitz constant is read from $n$ numbers exactly, not bounded from above | `op_norm_sq_le`, `op_norm_attained` |
| `[L]` | **Bounded composition defect for quantized codes**: if $\lvert c\rvert\le A$, $\lvert d'\rvert\le B$, $\lvert d-d'\rvert\le\delta_d$, $\lvert c-c'\rvert\le\delta_c$, then $\lVert(T_cT_d-T_{c'}T_{d'})x\rVert^2\le(A\delta_d+B\delta_c)^2\lVert x\rVert^2$ | Entrywise code errors. Composition and certificate both stay in code space | `comp_defect` |
| `[L-known]` | Dyadic convolution: $T_cx(u)=\sum_vh(u\oplus v)\,x(v)$ with $h=2^{-k}Hc$ | The dyadic counterpart of the Fourier formula for convolution layers | `op_eq_dyadic_conv` |

## Why it matters

Rotating by $H/\sqrt n$ preserves Euclidean norms and spreads concentrated mass evenly over all
coordinates. The rotation can be applied in $n\log_2 n$ additions without ever forming the
$n\times n$ matrix, so a structured orthogonal transform costs no dense storage or
multiplications.

## Verify

```bash
lake exe cache get
scripts/audit.sh            # compiles each file and checks sorry, warnings and axioms
```

Pin: `leanprover/lean4:v4.33.1`, Mathlib `0df444a` (v4.33.1).
