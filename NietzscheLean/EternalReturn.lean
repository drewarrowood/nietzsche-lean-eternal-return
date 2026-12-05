/-
  EternalReturn.lean — the finite-state, reversible-law skeleton of the 1881 return argument.

  What this file proves (nothing more):
    (a) finite state space, any deterministic law f : α → α  ⇒  every orbit is eventually periodic;
    (b) finite state space, f injective (hence bijective)    ⇒  every state is periodic, period > 0
        (a pure cycle: no prelude, the history returns to its own start);
    (c) neither premise can be dropped: ℕ with succ (injective, infinite) has no periodic point;
        Bool with the constant-false law (finite, not injective) has a state that never returns.

  What it does NOT prove: that the world has finitely many states, that its law is reversible,
  or anything about Gay Science §341, which is a question put to a life, not a lemma.

  Build:  lake exe cache get && lake build
-/
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fintype.Pigeonhole

namespace EternalReturn

open Function

/-- (a) On a finite state space every orbit of a deterministic law is eventually periodic:
there are `m < n` with `f^[m] x = f^[n] x`. (Pigeonhole on the infinite sequence `n ↦ f^[n] x`.) -/
theorem eventually_periodic {α : Type*} [Finite α] (f : α → α) (x : α) :
    ∃ m n : ℕ, m < n ∧ f^[m] x = f^[n] x := by
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] x)
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, h⟩
  · exact ⟨b, a, hgt, h.symm⟩

/-- (b) If the law is also reversible (injective; on a finite set this is bijective),
every state is periodic with a positive period: the orbit is a pure cycle, with no prelude. -/
theorem all_periodic {α : Type*} [Finite α] {f : α → α} (hf : Bijective f) (x : α) :
    ∃ p : ℕ, 0 < p ∧ IsPeriodicPt f p x := by
  obtain ⟨m, n, hmn, h⟩ := eventually_periodic f x
  refine ⟨n - m, Nat.sub_pos_of_lt hmn, ?_⟩
  have hinj : Injective (f^[m]) := hf.injective.iterate m
  apply hinj
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hmn.le]
  exact h.symm

/-- (c1) Reversibility alone is not enough: `succ` on `ℕ` is injective, yet nothing returns. -/
theorem infinite_needed : ∀ x : ℕ, ∀ p : ℕ, 0 < p → ¬ IsPeriodicPt Nat.succ p x := by
  have h' : ∀ p x : ℕ, Nat.succ^[p] x = x + p := by
    intro p
    induction p with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply, ih]; omega
  intro x p hp h
  have := h.eq
  rw [h'] at this
  omega

/-- (c2) Finiteness alone is not enough: the constant-`false` law on `Bool` is deterministic
and finite, but `true` is never visited again. -/
theorem reversible_needed : ∀ p : ℕ, 0 < p → ¬ IsPeriodicPt (fun _ : Bool => false) p true := by
  intro p hp h
  have key : ∀ q : ℕ, 0 < q → (fun _ : Bool => false)^[q] true = false := by
    intro q hq
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [Function.iterate_succ_apply]
    clear hq
    induction r with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply]; exact ih
  have := h.eq
  rw [key p hp] at this
  exact Bool.false_ne_true this


/-! (d) For point 3 of the essay: where the kernel itself decides "same".
  Proof irrelevance is built into definitional equality: any two proofs of one proposition are
  identified by `rfl`, with no argument. And `2 / 3 = 0` in `ℕ` holds by `rfl` too. -/
theorem proof_irrelevance_by_rfl (p : Prop) (h₁ h₂ : p) : h₁ = h₂ := rfl

theorem two_div_three : (2 : ℕ) / 3 = 0 := rfl

end EternalReturn

#print axioms EternalReturn.eventually_periodic
#print axioms EternalReturn.all_periodic
#print axioms EternalReturn.infinite_needed
#print axioms EternalReturn.reversible_needed
#print axioms EternalReturn.proof_irrelevance_by_rfl
#print axioms EternalReturn.two_div_three
