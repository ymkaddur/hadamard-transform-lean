# hadamard-transform-lean

Lean 4 + Mathlib proofs about the **Walsh–Hadamard transform** on $\{0,1\}^k$ ($n = 2^k$):
orthogonality, the fast butterfly factorization with its exact operation count, and incoherence
(spreading of spikes).

Every statement is labelled **[L]**: proved by the Lean kernel with no `sorry`, no warnings, and
only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. All of them are in
[`WalshHadamard.lean`](WalshHadamard.lean).

Notation: $H_{uv}=\prod_i s(u_i,v_i)$ with $s(a,b)=-1$ if $a\wedge b$ and $1$ otherwise, and
$(Hx)_u=\sum_v H_{uv}x_v$.

| Statement | Lean name |
|-----------|-----------|
| Orthogonality of the rows: $\sum_v H_{uv}H_{u'v} = 2^k\,[u=u']$ | `walsh_orth` |
| Involution up to scale: $H(Hx) = 2^k x$ | `hadamard_hadamard` |
| Parseval: $\sum_u (Hx)_u^2 = 2^k \sum_v x_v^2$, i.e. $H/\sqrt n$ is orthogonal | `parseval` |
| **Fast transform without the matrix.** One butterfly level ($x_0+x_1$, $x_0-x_1$) followed by two half-size transforms equals the dense transform | `fwht_eq_hadamard` |
| Exact cost: $k\,2^k$ additions/subtractions and **no multiplications** | `fwhtAdds_eq` |
| Strictly cheaper than the dense product with $\pm1$ entries, which takes $2^k(2^k-1)$ additions, for $k\ge 2$ | `fwht_lt_dense` |
| Incoherence: $\lvert(Hx)_u\rvert \le \sum_v \lvert x_v\rvert$ | `abs_hadamard_le` |
| A spike is spread perfectly: $\lvert(He_w)_u\rvert = 1$ for every $u$, so after normalization every coordinate is $1/\sqrt n$ | `hadamard_spike` |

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
