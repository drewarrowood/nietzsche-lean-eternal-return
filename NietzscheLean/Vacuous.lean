import Mathlib

/-! The theorem that says nothing: Lean accepts it, and it is true,
because `m ≤ n` lets `m = n`. Compare `returns_within_card`, which says `m < n`. -/
theorem returns_vacuous {α : Type} (f : α → α) (x : α) :
    ∃ m n : ℕ, m ≤ n ∧ f^[m] x = f^[n] x :=
  ⟨0, 0, le_refl 0, rfl⟩

#print axioms returns_vacuous
