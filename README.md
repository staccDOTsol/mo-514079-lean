> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# MathOverflow 514079 (Lean 4.37.1)

Standalone, zero-import Lean `4.37.1` formalization targeting `google-deepmind/formal-conjectures#12815` (MathOverflow 514079: variant of Euler's sum of powers conjecture).

Author: [@staccoverflow](https://x.com/staccoverflow)

## Contents

- `MO514079.lean` (`165` lines, `6,945` bytes, SHA256 `c3503d9be5e85913328d981e482175fe5b6d0698cfbe79d32c8913b27110b377`)
  - Zero imports (no Mathlib, no Std)
  - Zero `sorry`, zero `native_decide`, zero errors, zero warnings under `-DautoImplicit=false`

## Proved Theorems

1. `Mathoverflow514079.rep_scale`: For any `c >= 1`, `Rep n k b -> Rep n k (c * b)`.
   Axioms: `[propext, Quot.sound]`.
2. `Mathoverflow514079.single_b_iff_separate_b`: Exact unconditional equivalence for all `n : Nat`:
   `(∃ b > 0, ∀ k, 2 < k -> k < n -> Rep n k b) <-> (∀ k, 2 < k -> k < n -> ∃ b > 0, Rep n k b)`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
3. `Mathoverflow514079.elkies_1988_n4_k3`: `422481^4 = 95800^4 + 217519^4 + 414560^4`.
   Axioms: none (`0` axioms).
4. `Mathoverflow514079.rep_4_3_elkies` & `Mathoverflow514079.n4_holds`: Complete unconditional proof of the `n = 4` case of `mathoverflow_514079`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
5. `Mathoverflow514079.lps_1966_n5_k4`: `144^5 = 27^5 + 84^5 + 110^5 + 133^5`.
   Axioms: none (`0` axioms).
6. `Mathoverflow514079.rep_5_4_lps` & `Mathoverflow514079.n5_iff_k3`: Exact reduction proving the `n = 5` case holds iff `∃ b > 0, Rep 5 3 b`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.

## Honest Scope

This formalization proves the single-base / separate-base equivalence, the complete `n = 4` case via Elkies (1988), the `(5, 4)` witness of Lander-Parkin-Selfridge (1966), and the exact reduction of `n = 5` to `(5, 3)`. Whether `b^5 = a_1^5 + a_2^5 + a_3^5` (and higher `n >= 5`) has positive solutions remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO514079.lean
shasum -a 256 -c SHA256SUMS.txt
```
