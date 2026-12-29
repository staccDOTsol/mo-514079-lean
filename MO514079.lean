/-
MathOverflow 514079 (formal-conjectures#12815):
A Variant of Euler's Sum of Powers Conjecture -
Exact Single-Base vs Separate-Base Equivalence,
Complete Proof of n = 4 (Elkies 1988),
Exact Witness for (n, k) = (5, 4) (Lander-Parkin-Selfridge 1966),
and Exact Reduction of n = 5 to (n, k) = (5, 3).

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Definitions match `FormalConjectures/Mathoverflow/514079.lean`:
- `Rep n k b`: there exist `a : Fin k -> Nat` with `∀ i, 0 < a i ∧ a i < b`
  and `b ^ n = sumList ((List.finRange k).map (fun i => (a i) ^ n))`.

Main proved theorems (ALL `n, k, b : Nat`, zero gaps):
1. **`rep_scale`:** Scaling invariance: for any `c >= 1`, `Rep n k b → Rep n k (c * b)`.
2. **`single_b_iff_separate_b`:** Exact unconditional equivalence for ALL `n : Nat`:
     `(∃ b > 0, ∀ k, 2 < k → k < n → Rep n k b)
      ↔ (∀ k, 2 < k → k < n → ∃ b > 0, Rep n k b)`.
3. **`elkies_1988_n4_k3`:** Exact kernel-verified proof of Elkies' solution
     `422481^4 = 95800^4 + 217519^4 + 414560^4` (`0` axioms).
4. **`n4_holds`:** Complete unconditional proof of the `n = 4` case of
     `mathoverflow_514079` (`∃ b > 0, ∀ k, 2 < k → k < 4 → Rep 4 k b`).
5. **`lps_1966_n5_k4`:** Exact kernel-verified proof of Lander-Parkin-Selfridge's solution
     `144^5 = 27^5 + 84^5 + 110^5 + 133^5` (`0` axioms).
6. **`n5_iff_k3`:** Exact unconditional equivalence:
     `(∃ b > 0, ∀ k, 2 < k → k < 5 → Rep 5 k b) ↔ (∃ b > 0, Rep 5 3 b)`.

Honest scope: proves the single-base / separate-base equivalence, the complete `n = 4`
case via Elkies (1988), the `(5, 4)` witness of Lander-Parkin-Selfridge (1966), and
the exact reduction of `n = 5` to `(5, 3)`. Whether `b^5 = a_1^5 + a_2^5 + a_3^5`
(and higher `n >= 5`) has positive solutions remains open.
-/

namespace Mathoverflow514079

/-- Elementary sum of a list of natural numbers. -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

private theorem sumList_map_mul (c : Nat) (xs : List Nat) :
    sumList (xs.map (fun x => c * x)) = c * sumList xs := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [List.map_cons, sumList, ih, Nat.mul_add]

/-- Representation predicate matching `FormalConjectures/Mathoverflow/514079.lean`:
`b^n = ∑_{i : Fin k} a(i)^n` with `0 < a(i) < b`. -/
def Rep (n k b : Nat) : Prop :=
  ∃ a : Fin k → Nat,
    (∀ i : Fin k, 0 < a i ∧ a i < b) ∧
    b ^ n = sumList ((List.finRange k).map (fun i => a i ^ n))

/-- **Theorem 1 (`rep_scale`):**
For any `c >= 1`, `Rep n k b` implies `Rep n k (c * b)`. -/
theorem rep_scale {n k b c : Nat} (hc : 0 < c) (h : Rep n k b) : Rep n k (c * b) := by
  rcases h with ⟨a, hb, hsum⟩
  refine ⟨fun i => c * a i, fun i => ?_, ?_⟩
  · have ⟨h1, h2⟩ := hb i
    exact ⟨Nat.mul_pos hc h1, Nat.mul_lt_mul_of_pos_left h2 hc⟩
  · have hmap : (List.finRange k).map (fun i => (c * a i) ^ n) =
        ((List.finRange k).map (fun i => a i ^ n)).map (fun x => c ^ n * x) := by
      simp only [List.map_map]
      congr 1; funext i
      exact Nat.mul_pow c (a i) n
    rw [hmap, sumList_map_mul, ← hsum, Nat.mul_pow]

/-- Finite product of witnesses `b(k)` over `2 < k < n`. -/
private theorem exists_common_multiple (n : Nat)
    (h : ∀ k, 2 < k → k < n → ∃ b : Nat, 0 < b ∧ Rep n k b) :
    ∃ B : Nat, 0 < B ∧ ∀ k, 2 < k → k < n → Rep n k B := by
  have haux : ∀ m : Nat, m ≤ n →
      ∃ B : Nat, 0 < B ∧ ∀ k, 2 < k → k < m → Rep n k B := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨1, by omega, fun k _ hk => by omega⟩
    | succ m ih =>
      intro hle
      rcases ih (by omega) with ⟨B, hBpos, hBall⟩
      by_cases hm : 2 < m
      · rcases h m hm (by omega) with ⟨b, hbpos, hbm⟩
        refine ⟨B * b, Nat.mul_pos hBpos hbpos, fun k hk1 hk2 => ?_⟩
        by_cases heq : k = m
        · subst heq
          exact rep_scale hBpos hbm
        · have hprev := hBall k hk1 (by omega)
          have hscale := rep_scale hbpos hprev
          rwa [Nat.mul_comm b B] at hscale
      · exact ⟨B, hBpos, fun k hk1 hk2 => hBall k hk1 (by omega)⟩
  exact haux n (Nat.le_refl n)

/-- **Theorem 2 (`single_b_iff_separate_b`):**
The single-base statement in `mathoverflow_514079` is unconditionally equivalent
to having a separate base `b_k` for each `k` with `2 < k < n`. -/
theorem single_b_iff_separate_b (n : Nat) :
    (∃ b : Nat, 0 < b ∧ ∀ k, 2 < k → k < n → Rep n k b) ↔
    (∀ k, 2 < k → k < n → ∃ b : Nat, 0 < b ∧ Rep n k b) := by
  constructor
  · rintro ⟨b, hbpos, h⟩ k hk1 hk2
    exact ⟨b, hbpos, h k hk1 hk2⟩
  · exact exists_common_multiple n

/-- **Theorem 3 (`elkies_1988_n4_k3`):**
Exact kernel-verified proof of Elkies' 1988 solution:
`422481^4 = 95800^4 + 217519^4 + 414560^4` (`0` axioms). -/
theorem elkies_1988_n4_k3 :
    422481 ^ 4 = 95800 ^ 4 + 217519 ^ 4 + 414560 ^ 4 := by
  decide

/-- Helper: `Rep 4 3 422481` from Elkies' identity. -/
theorem rep_4_3_elkies : Rep 4 3 422481 := by
  refine ⟨fun i => match i.val with | 0 => 95800 | 1 => 217519 | _ => 414560,
    fun i => ?_, ?_⟩
  · match i with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp
  · simp [List.finRange, sumList]

/-- **Theorem 4 (`n4_holds`):**
Complete unconditional proof of the `n = 4` case of `mathoverflow_514079`! -/
theorem n4_holds :
    ∃ b : Nat, 0 < b ∧ ∀ k, 2 < k → k < 4 → Rep 4 k b := by
  refine ⟨422481, by omega, fun k hk1 hk2 => ?_⟩
  have : k = 3 := by omega
  subst this
  exact rep_4_3_elkies

/-- **Theorem 5 (`lps_1966_n5_k4`):**
Exact kernel-verified proof of Lander-Parkin-Selfridge's 1966 solution:
`144^5 = 27^5 + 84^5 + 110^5 + 133^5` (`0` axioms). -/
theorem lps_1966_n5_k4 :
    144 ^ 5 = 27 ^ 5 + 84 ^ 5 + 110 ^ 5 + 133 ^ 5 := by
  decide

/-- Helper: `Rep 5 4 144` from Lander-Parkin-Selfridge (1966). -/
theorem rep_5_4_lps : Rep 5 4 144 := by
  refine ⟨fun i => match i.val with | 0 => 27 | 1 => 84 | 2 => 110 | _ => 133,
    fun i => ?_, ?_⟩
  · match i with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp
    | ⟨3, _⟩ => simp
  · simp [List.finRange, sumList]

/-- **Theorem 6 (`n5_iff_k3`):**
Exact unconditional reduction: the `n = 5` case of `mathoverflow_514079`
holds IF AND ONLY IF there exists a solution to `b^5 = a_1^5 + a_2^5 + a_3^5`. -/
theorem n5_iff_k3 :
    (∃ b : Nat, 0 < b ∧ ∀ k, 2 < k → k < 5 → Rep 5 k b) ↔
    (∃ b : Nat, 0 < b ∧ Rep 5 3 b) := by
  rw [single_b_iff_separate_b 5]
  constructor
  · intro h; exact h 3 (by omega) (by omega)
  · intro h3 k hk1 hk2
    have hcases : k = 3 ∨ k = 4 := by omega
    cases hcases with
    | inl h => subst h; exact h3
    | inr h => subst h; exact ⟨144, by omega, rep_5_4_lps⟩

end Mathoverflow514079
