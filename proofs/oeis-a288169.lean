import OMAStatements.S_oeis_a288169
import Mathlib

namespace OMA.A288169

open OMA.S_oeis_a288169 Filter

def initialWord : List Bool :=
  [false, false, true, false, false, false, false, false,
   false, true, false, false, false, true, false, false,
   false, true, false, false, false, false, false, false,
   true, false, false, false, false, false, false, false,
   true, false, false, false, false, false, false, false,
   true, false, false, false, true, false, false, false]

lemma stable (tail : List Bool) :
    (step (initialWord ++ tail)).take 48 = initialWord := by
  rfl

lemma word_prefix (k : ℕ) : (word (k + 5)).take 48 = initialWord := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (step (word (k + 5))).take 48 = initialWord
    have h : word (k + 5) = initialWord ++ (word (k + 5)).drop 48 := by
      calc
        _ = (word (k + 5)).take 48 ++ (word (k + 5)).drop 48 :=
          (List.take_append_drop 48 _).symm
        _ = _ := by rw [ih]
    rw [h]
    exact stable _

lemma eventually_prefix :
    ∀ᶠ t : ℕ in atTop, ∃ tail, word t = initialWord ++ tail := by
  filter_upwards [eventually_ge_atTop 5] with t ht
  have hp := word_prefix (t - 5)
  rw [Nat.sub_add_cancel ht] at hp
  exact ⟨(word t).drop 48, by rw [← hp, List.take_append_drop]⟩

lemma first_eight : ∀ᶠ t : ℕ in atTop,
    (places true 1 (word t)).take 8 = [3, 10, 14, 18, 25, 33, 41, 45] := by
  filter_upwards [eventually_prefix] with t ht
  obtain ⟨tail, h⟩ := ht
  rw [h]
  rfl

lemma first_position : isPosition 1 3 := by
  filter_upwards [eventually_prefix] with t ht
  obtain ⟨tail, h⟩ := ht
  rw [h]
  rfl

end OMA.A288169

open OMA.S_oeis_a288169 OMA.A288169 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288169.main) := by
  rintro ⟨a, positions, bounds⟩
  have hp := positions 1 (by decide)
  obtain ⟨t, ht, hfirst⟩ := (hp.and first_position).exists
  have ha : a 1 = 3 := Option.some.inj (ht.symm.trans hfirst)
  have bad := (bounds 1 (by decide)).2
  norm_num [ha] at bad
