/-
  Potential.lean — written for the Nietzsche lecture answering Aristotle's Lecture VI.

  Aristotle (Phys. III.6 206a27–29): the infinite is "always another and another taken,
  and what is taken is always finite". The question here: does the finite-state return
  argument need a *completed* infinite time, or only a finite taking?

  Answer proved below: a finite taking is enough. Within the first `card α + 1` moments,
  some state has already come back. No step past `card α` is ever looked at.
-/
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Iterate

namespace EternalReturn

open Function

/-- A first, tiny theorem for beginners: two plus two is four, checked by computation. -/
theorem two_add_two : 2 + 2 = 4 := rfl

/-- Return within a bound: on a state space with `Fintype.card α` states, some state of the
orbit of `x` repeats at moments `m < n ≤ card α`. Only finitely many steps are used. -/
theorem returns_within_card {α : Type*} [Fintype α] (f : α → α) (x : α) :
    ∃ m n : ℕ, m < n ∧ n ≤ Fintype.card α ∧ f^[m] x = f^[n] x := by
  obtain ⟨a, b, hab, h⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card α + 1) => f^[i] x)
      (by simp)
  have ha := a.isLt
  have hb := b.isLt
  have hne : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨a, b, hlt, by omega, h⟩
  · exact ⟨b, a, hgt, by omega, h.symm⟩

end EternalReturn

#print axioms EternalReturn.two_add_two
#print axioms EternalReturn.returns_within_card
