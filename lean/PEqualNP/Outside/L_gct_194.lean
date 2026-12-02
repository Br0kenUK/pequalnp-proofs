import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace PEqualNP.Outside.L_gct_194

def table : List (List ℕ) := [
  [0, 1, 2, 3],
  [0, 1, 2, 4],
  [0, 1, 3, 2],
  [0, 1, 3, 4],
  [0, 1, 4, 2],
  [0, 1, 4, 3],
  [0, 2, 1, 3],
  [0, 2, 1, 4],
  [0, 2, 3, 1],
  [0, 2, 3, 4],
  [0, 2, 4, 1],
  [0, 2, 4, 3],
  [0, 3, 1, 2],
  [0, 3, 1, 4],
  [0, 3, 2, 1],
  [0, 3, 2, 4],
  [0, 3, 4, 1],
  [0, 3, 4, 2],
  [0, 4, 1, 2],
  [0, 4, 1, 3],
  [0, 4, 2, 1],
  [0, 4, 2, 3],
  [0, 4, 3, 1],
  [0, 4, 3, 2],
  [1, 0, 2, 3],
  [1, 0, 2, 4],
  [1, 0, 3, 2],
  [1, 0, 3, 4],
  [1, 0, 4, 2],
  [1, 0, 4, 3],
  [1, 2, 0, 3],
  [1, 2, 0, 4],
  [1, 2, 3, 0],
  [1, 2, 3, 4],
  [1, 2, 4, 0],
  [1, 2, 4, 3],
  [1, 3, 0, 2],
  [1, 3, 0, 4],
  [1, 3, 2, 0],
  [1, 3, 2, 4],
  [1, 3, 4, 0],
  [1, 3, 4, 2],
  [1, 4, 0, 2],
  [1, 4, 0, 3],
  [1, 4, 2, 0],
  [1, 4, 2, 3],
  [1, 4, 3, 0],
  [1, 4, 3, 2],
  [2, 0, 1, 3],
  [2, 0, 1, 4],
  [2, 0, 3, 1],
  [2, 0, 3, 4],
  [2, 0, 4, 1],
  [2, 0, 4, 3],
  [2, 1, 0, 3],
  [2, 1, 0, 4],
  [2, 1, 3, 0],
  [2, 1, 3, 4],
  [2, 1, 4, 0],
  [2, 1, 4, 3],
  [2, 3, 0, 1],
  [2, 3, 0, 4],
  [2, 3, 1, 0],
  [2, 3, 1, 4],
  [2, 3, 4, 0],
  [2, 3, 4, 1],
  [2, 4, 0, 1],
  [2, 4, 0, 3],
  [2, 4, 1, 0],
  [2, 4, 1, 3],
  [2, 4, 3, 0],
  [2, 4, 3, 1],
  [3, 0, 1, 2],
  [3, 0, 1, 4],
  [3, 0, 2, 1],
  [3, 0, 2, 4],
  [3, 0, 4, 1],
  [3, 0, 4, 2],
  [3, 1, 0, 2],
  [3, 1, 0, 4],
  [3, 1, 2, 0],
  [3, 1, 2, 4],
  [3, 1, 4, 0],
  [3, 1, 4, 2],
  [3, 2, 0, 1],
  [3, 2, 0, 4],
  [3, 2, 1, 0],
  [3, 2, 1, 4],
  [3, 2, 4, 0],
  [3, 2, 4, 1],
  [3, 4, 0, 1],
  [3, 4, 0, 2],
  [3, 4, 1, 0],
  [3, 4, 1, 2],
  [3, 4, 2, 0],
  [3, 4, 2, 1],
  [4, 0, 1, 2],
  [4, 0, 1, 3],
  [4, 0, 2, 1],
  [4, 0, 2, 3],
  [4, 0, 3, 1],
  [4, 0, 3, 2],
  [4, 1, 0, 2],
  [4, 1, 0, 3],
  [4, 1, 2, 0],
  [4, 1, 2, 3],
  [4, 1, 3, 0],
  [4, 1, 3, 2],
  [4, 2, 0, 1],
  [4, 2, 0, 3],
  [4, 2, 1, 0],
  [4, 2, 1, 3],
  [4, 2, 3, 0],
  [4, 2, 3, 1],
  [4, 3, 0, 1],
  [4, 3, 0, 2],
  [4, 3, 1, 0],
  [4, 3, 1, 2],
  [4, 3, 2, 0],
  [4, 3, 2, 1]]

def entry (i : Fin 120) (j : Fin 4) : Fin 5 :=
  Fin.ofNat 5 ((table.getD i.val []).getD j.val 0)

lemma entry_injective (i : Fin 120) : Function.Injective (entry i) := by
  have h : ∀ (i : Fin 120) (a b : Fin 4), entry i a = entry i b → a = b := by decide +kernel
  exact h i

def emb (i : Fin 120) : Fin 4 ↪ Fin 5 := ⟨entry i, entry_injective i⟩

lemma recover (i : Fin 120) : table.idxOf (List.ofFn (fun j : Fin 4 => (entry i j).val)) = i.val := by
  have h : ∀ i : Fin 120, table.idxOf (List.ofFn (fun j : Fin 4 => (entry i j).val)) = i.val := by
    decide +kernel
  exact h i

lemma emb_injective : Function.Injective emb := by
  intro i j he
  apply Fin.ext
  rw [← recover i, ← recover j]
  change table.idxOf (List.ofFn (fun k : Fin 4 => (emb i k).val)) =
    table.idxOf (List.ofFn (fun k : Fin 4 => (emb j k).val))
  rw [he]

noncomputable def enumerator : Fin 120 ≃ (Fin 4 ↪ Fin 5) :=
  Equiv.ofBijective emb (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨emb_injective, ?_⟩
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    decide)

def factor (c d : ℂ) (j : Fin 4) (r : Fin 5) : ℂ :=
  1 + (if r.val = 4 then d * (if j.val = 0 then (1 : ℂ) else if j.val = 1 then -1 else 0)
    else c * (if j.val = r.val then (1 : ℂ) else if j.val = (r.val + 1) % 4 then Complex.I
      else if j.val = (r.val + 2) % 4 then -Complex.I else -1))

end PEqualNP.Outside.L_gct_194

open PEqualNP.Outside.L_gct_194 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_gct_194 : (∀ c d : ℂ, (∑ f : Fin 4 ↪ Fin 5, ∏ j : Fin 4, (1 + (if (f j).val = 4 then d * (if j.val = 0 then (1 : ℂ) else if j.val = 1 then -1 else 0) else c * (if j.val = (f j).val then (1 : ℂ) else if j.val = ((f j).val + 1) % 4 then Complex.I else if j.val = ((f j).val + 2) % 4 then -Complex.I else -1)))) = 120) := by
  intro c d
  let T := factor c d
  change (∑ f : Fin 4 ↪ Fin 5, ∏ j : Fin 4, T j (f j)) = 120
  rw [← Equiv.sum_comp enumerator]
  change (∑ i : Fin 120, ∏ j : Fin 4, T j (entry i j)) = 120
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.prod_univ_four]
  change ((T 0 0 * T 1 1 * T 2 2 * T 3 3) + (
      (T 0 0 * T 1 1 * T 2 2 * T 3 4) + (
      (T 0 0 * T 1 1 * T 2 3 * T 3 2) + (
      (T 0 0 * T 1 1 * T 2 3 * T 3 4) + (
      (T 0 0 * T 1 1 * T 2 4 * T 3 2) + (
      (T 0 0 * T 1 1 * T 2 4 * T 3 3) + (
      (T 0 0 * T 1 2 * T 2 1 * T 3 3) + (
      (T 0 0 * T 1 2 * T 2 1 * T 3 4) + (
      (T 0 0 * T 1 2 * T 2 3 * T 3 1) + (
      (T 0 0 * T 1 2 * T 2 3 * T 3 4) + (
      (T 0 0 * T 1 2 * T 2 4 * T 3 1) + (
      (T 0 0 * T 1 2 * T 2 4 * T 3 3) + (
      (T 0 0 * T 1 3 * T 2 1 * T 3 2) + (
      (T 0 0 * T 1 3 * T 2 1 * T 3 4) + (
      (T 0 0 * T 1 3 * T 2 2 * T 3 1) + (
      (T 0 0 * T 1 3 * T 2 2 * T 3 4) + (
      (T 0 0 * T 1 3 * T 2 4 * T 3 1) + (
      (T 0 0 * T 1 3 * T 2 4 * T 3 2) + (
      (T 0 0 * T 1 4 * T 2 1 * T 3 2) + (
      (T 0 0 * T 1 4 * T 2 1 * T 3 3) + (
      (T 0 0 * T 1 4 * T 2 2 * T 3 1) + (
      (T 0 0 * T 1 4 * T 2 2 * T 3 3) + (
      (T 0 0 * T 1 4 * T 2 3 * T 3 1) + (
      (T 0 0 * T 1 4 * T 2 3 * T 3 2) + (
      (T 0 1 * T 1 0 * T 2 2 * T 3 3) + (
      (T 0 1 * T 1 0 * T 2 2 * T 3 4) + (
      (T 0 1 * T 1 0 * T 2 3 * T 3 2) + (
      (T 0 1 * T 1 0 * T 2 3 * T 3 4) + (
      (T 0 1 * T 1 0 * T 2 4 * T 3 2) + (
      (T 0 1 * T 1 0 * T 2 4 * T 3 3) + (
      (T 0 1 * T 1 2 * T 2 0 * T 3 3) + (
      (T 0 1 * T 1 2 * T 2 0 * T 3 4) + (
      (T 0 1 * T 1 2 * T 2 3 * T 3 0) + (
      (T 0 1 * T 1 2 * T 2 3 * T 3 4) + (
      (T 0 1 * T 1 2 * T 2 4 * T 3 0) + (
      (T 0 1 * T 1 2 * T 2 4 * T 3 3) + (
      (T 0 1 * T 1 3 * T 2 0 * T 3 2) + (
      (T 0 1 * T 1 3 * T 2 0 * T 3 4) + (
      (T 0 1 * T 1 3 * T 2 2 * T 3 0) + (
      (T 0 1 * T 1 3 * T 2 2 * T 3 4) + (
      (T 0 1 * T 1 3 * T 2 4 * T 3 0) + (
      (T 0 1 * T 1 3 * T 2 4 * T 3 2) + (
      (T 0 1 * T 1 4 * T 2 0 * T 3 2) + (
      (T 0 1 * T 1 4 * T 2 0 * T 3 3) + (
      (T 0 1 * T 1 4 * T 2 2 * T 3 0) + (
      (T 0 1 * T 1 4 * T 2 2 * T 3 3) + (
      (T 0 1 * T 1 4 * T 2 3 * T 3 0) + (
      (T 0 1 * T 1 4 * T 2 3 * T 3 2) + (
      (T 0 2 * T 1 0 * T 2 1 * T 3 3) + (
      (T 0 2 * T 1 0 * T 2 1 * T 3 4) + (
      (T 0 2 * T 1 0 * T 2 3 * T 3 1) + (
      (T 0 2 * T 1 0 * T 2 3 * T 3 4) + (
      (T 0 2 * T 1 0 * T 2 4 * T 3 1) + (
      (T 0 2 * T 1 0 * T 2 4 * T 3 3) + (
      (T 0 2 * T 1 1 * T 2 0 * T 3 3) + (
      (T 0 2 * T 1 1 * T 2 0 * T 3 4) + (
      (T 0 2 * T 1 1 * T 2 3 * T 3 0) + (
      (T 0 2 * T 1 1 * T 2 3 * T 3 4) + (
      (T 0 2 * T 1 1 * T 2 4 * T 3 0) + (
      (T 0 2 * T 1 1 * T 2 4 * T 3 3) + (
      (T 0 2 * T 1 3 * T 2 0 * T 3 1) + (
      (T 0 2 * T 1 3 * T 2 0 * T 3 4) + (
      (T 0 2 * T 1 3 * T 2 1 * T 3 0) + (
      (T 0 2 * T 1 3 * T 2 1 * T 3 4) + (
      (T 0 2 * T 1 3 * T 2 4 * T 3 0) + (
      (T 0 2 * T 1 3 * T 2 4 * T 3 1) + (
      (T 0 2 * T 1 4 * T 2 0 * T 3 1) + (
      (T 0 2 * T 1 4 * T 2 0 * T 3 3) + (
      (T 0 2 * T 1 4 * T 2 1 * T 3 0) + (
      (T 0 2 * T 1 4 * T 2 1 * T 3 3) + (
      (T 0 2 * T 1 4 * T 2 3 * T 3 0) + (
      (T 0 2 * T 1 4 * T 2 3 * T 3 1) + (
      (T 0 3 * T 1 0 * T 2 1 * T 3 2) + (
      (T 0 3 * T 1 0 * T 2 1 * T 3 4) + (
      (T 0 3 * T 1 0 * T 2 2 * T 3 1) + (
      (T 0 3 * T 1 0 * T 2 2 * T 3 4) + (
      (T 0 3 * T 1 0 * T 2 4 * T 3 1) + (
      (T 0 3 * T 1 0 * T 2 4 * T 3 2) + (
      (T 0 3 * T 1 1 * T 2 0 * T 3 2) + (
      (T 0 3 * T 1 1 * T 2 0 * T 3 4) + (
      (T 0 3 * T 1 1 * T 2 2 * T 3 0) + (
      (T 0 3 * T 1 1 * T 2 2 * T 3 4) + (
      (T 0 3 * T 1 1 * T 2 4 * T 3 0) + (
      (T 0 3 * T 1 1 * T 2 4 * T 3 2) + (
      (T 0 3 * T 1 2 * T 2 0 * T 3 1) + (
      (T 0 3 * T 1 2 * T 2 0 * T 3 4) + (
      (T 0 3 * T 1 2 * T 2 1 * T 3 0) + (
      (T 0 3 * T 1 2 * T 2 1 * T 3 4) + (
      (T 0 3 * T 1 2 * T 2 4 * T 3 0) + (
      (T 0 3 * T 1 2 * T 2 4 * T 3 1) + (
      (T 0 3 * T 1 4 * T 2 0 * T 3 1) + (
      (T 0 3 * T 1 4 * T 2 0 * T 3 2) + (
      (T 0 3 * T 1 4 * T 2 1 * T 3 0) + (
      (T 0 3 * T 1 4 * T 2 1 * T 3 2) + (
      (T 0 3 * T 1 4 * T 2 2 * T 3 0) + (
      (T 0 3 * T 1 4 * T 2 2 * T 3 1) + (
      (T 0 4 * T 1 0 * T 2 1 * T 3 2) + (
      (T 0 4 * T 1 0 * T 2 1 * T 3 3) + (
      (T 0 4 * T 1 0 * T 2 2 * T 3 1) + (
      (T 0 4 * T 1 0 * T 2 2 * T 3 3) + (
      (T 0 4 * T 1 0 * T 2 3 * T 3 1) + (
      (T 0 4 * T 1 0 * T 2 3 * T 3 2) + (
      (T 0 4 * T 1 1 * T 2 0 * T 3 2) + (
      (T 0 4 * T 1 1 * T 2 0 * T 3 3) + (
      (T 0 4 * T 1 1 * T 2 2 * T 3 0) + (
      (T 0 4 * T 1 1 * T 2 2 * T 3 3) + (
      (T 0 4 * T 1 1 * T 2 3 * T 3 0) + (
      (T 0 4 * T 1 1 * T 2 3 * T 3 2) + (
      (T 0 4 * T 1 2 * T 2 0 * T 3 1) + (
      (T 0 4 * T 1 2 * T 2 0 * T 3 3) + (
      (T 0 4 * T 1 2 * T 2 1 * T 3 0) + (
      (T 0 4 * T 1 2 * T 2 1 * T 3 3) + (
      (T 0 4 * T 1 2 * T 2 3 * T 3 0) + (
      (T 0 4 * T 1 2 * T 2 3 * T 3 1) + (
      (T 0 4 * T 1 3 * T 2 0 * T 3 1) + (
      (T 0 4 * T 1 3 * T 2 0 * T 3 2) + (
      (T 0 4 * T 1 3 * T 2 1 * T 3 0) + (
      (T 0 4 * T 1 3 * T 2 1 * T 3 2) + (
      (T 0 4 * T 1 3 * T 2 2 * T 3 0) + (
      (T 0 4 * T 1 3 * T 2 2 * T 3 1))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 120
  have T00 : T 0 0 = 1 + (c) := by norm_num [T, factor]
  have T01 : T 0 1 = 1 + (-c) := by norm_num [T, factor]
  have T02 : T 0 2 = 1 + (-(c * Complex.I)) := by norm_num [T, factor]
  have T03 : T 0 3 = 1 + (c * Complex.I) := by norm_num [T, factor]
  have T04 : T 0 4 = 1 + (d) := by norm_num [T, factor]
  have T10 : T 1 0 = 1 + (c * Complex.I) := by norm_num [T, factor]
  have T11 : T 1 1 = 1 + (c) := by norm_num [T, factor]
  have T12 : T 1 2 = 1 + (-c) := by norm_num [T, factor]
  have T13 : T 1 3 = 1 + (-(c * Complex.I)) := by norm_num [T, factor]
  have T14 : T 1 4 = 1 + (-d) := by norm_num [T, factor]
  have T20 : T 2 0 = 1 + (-(c * Complex.I)) := by norm_num [T, factor]
  have T21 : T 2 1 = 1 + (c * Complex.I) := by norm_num [T, factor]
  have T22 : T 2 2 = 1 + (c) := by norm_num [T, factor]
  have T23 : T 2 3 = 1 + (-c) := by norm_num [T, factor]
  have T24 : T 2 4 = 1 := by norm_num [T, factor]
  have T30 : T 3 0 = 1 + (-c) := by norm_num [T, factor]
  have T31 : T 3 1 = 1 + (-(c * Complex.I)) := by norm_num [T, factor]
  have T32 : T 3 2 = 1 + (c * Complex.I) := by norm_num [T, factor]
  have T33 : T 3 3 = 1 + (c) := by norm_num [T, factor]
  have T34 : T 3 4 = 1 := by norm_num [T, factor]
  simp only [T00, T01, T02, T03, T04, T10, T11, T12, T13, T14, T20, T21, T22, T23, T24, T30, T31, T32, T33, T34]
  linear_combination (2*c^2*(c^2*Complex.I^2 - 4*c^2*Complex.I + c^2 + 12)) * Complex.I_sq
