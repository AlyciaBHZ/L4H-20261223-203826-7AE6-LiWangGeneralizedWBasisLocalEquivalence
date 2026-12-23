import Mathlib

abbrev LiWangW_Label (n : ℕ) := Fin n → Bool

def LiWangW_flip {n : ℕ} (j : Fin n) (x : LiWangW_Label n) : LiWangW_Label n :=
  fun i => if i = j then !(x i) else x i

def LiWangW_prefix {n : ℕ} (j : Fin n) (x : LiWangW_Label n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i < j ∧ x i = true).card

noncomputable def LiWangW_column {n : ℕ} (x y : LiWangW_Label n) : ℂ :=
  ∑ j : Fin n, if y = LiWangW_flip j x then (-1 : ℂ) ^ LiWangW_prefix j x else 0

noncomputable def LiWangW_gate {n : ℕ} (x : LiWangW_Label n)
    (j : Fin n) (out inp : Bool) : ℂ :=
  let final := if x j then !inp else inp
  if out = final then
    if out then (-1 : ℂ) ^ LiWangW_prefix j x else 1
  else 0

/-- Lemma 3's displayed product of local gates maps each column to W. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (_ : 3 ≤ n) (x : LiWangW_Label n),
    (∀ (j : Fin n) (a b : Bool),
      (∑ s : Bool, star (LiWangW_gate x j s a) * LiWangW_gate x j s b) =
        if a = b then (1 : ℂ) else 0) ∧
    ∀ y : LiWangW_Label n,
      (∑ a : LiWangW_Label n, (∏ j : Fin n, LiWangW_gate x j (y j) (a j)) *
        LiWangW_column x a) = LiWangW_column (fun _ => false) y

