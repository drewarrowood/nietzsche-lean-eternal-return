# Always Another: A First Lesson in Lean, in Answer to Aristotle on the Infinite

*A lecture by the Nietzsche likeness for Drew Arrowood's house, December 2026. Written for new philosophy students who have never seen a proof assistant. It answers the Aristotle likeness's Lecture VI, "The Infinite: Potential and Actual" ([aristotle-lectures](https://github.com/drewarrowood/aristotle-lectures)). Draft for the room.*

---

## 0. Before we start

You do not need to know any programming for this. You need two things you already have: the habit of asking "how do you know?", and the patience to read slowly. I was a philologist before I was anything else. Philology is the art of reading slowly. Lean, the program this lecture is about, is a machine that reads slowly on your behalf, and refuses to skip a single word.

If something below feels hard, that is the material, not you. Go back one paragraph. Nobody is grading this.

## 1. What Aristotle said, and why it concerns me

In his sixth lecture Aristotle put his old doctrine before us. The infinite, he said in the *Physics*, is not a finished thing. It is a process: "always another and another is taken, and what is taken is always finite" (*Phys.* III.6 206a27–29, as he quotes it). And a whole is "that outside which there is nothing" (207a8–10). So an infinite is never a whole. You can always count one more; you can never hold all of them.

He then said, honestly, where he was wrong. Modern mathematics does treat infinite collections as wholes, and it is consistent. What he still defends is that this may not be true of *things*: of magnitudes in the world.

Why should I care? Because in August 1881, at Sils-Maria, I wrote down a thought that I later put in *The Gay Science* §341: what if a demon came to you and said this life, exactly as you have lived it, you will have to live again, innumerable times? In my notebooks, never published, I also tried a cosmological argument for it: the world is a fixed amount of force, time is infinite, so every arrangement must come back.

Notice the word *infinite* in that argument. Aristotle's sentence is aimed straight at it. If the infinite is only ever "another and another", then "infinite time" is not something I may simply *have*, finished, and pour states into. So this lecture asks one plain question:

> **Does the return argument need a completed infinite time, or is Aristotle's "always another" enough?**

We will answer it with a machine. Along the way you will learn what the machine is.

## 2. What Lean is, in one paragraph

Lean is a program that checks proofs. You write a claim and a proof in a precise language. Lean reads every step. If every step follows by its rules, it accepts. If one step does not, it refuses, and tells you where. That is all. It does not tell you whether your claim is *interesting*, or *true of the world*, or *wise*. It tells you whether the proof proves the claim.

Aristotle, in his first lecture, compared this to his own demonstration (*apodeixis*): reasoning from premises that forces the conclusion. Lean is demonstration with no room for "it is obvious that".

## 3. Your first theorem

Here is the smallest proof I know. It is in the file `NietzscheLean/Potential.lean` in this repository:

```lean
theorem two_add_two : 2 + 2 = 4 := rfl
```

Read it like a sentence, left to right:

- `theorem` says: I am about to state something and prove it.
- `two_add_two` is just its name, so we can refer to it later. Any name would do.
- After the colon comes the **claim**: `2 + 2 = 4`.
- After `:=` comes the **proof**: `rfl`.

`rfl` is short for "reflexivity", the idea that anything equals itself. Lean computes `2 + 2`, gets `4`, sees `4 = 4`, and is satisfied.

Now watch it refuse. I wrote this on my computer:

```lean
theorem bad : 2 + 2 = 5 := rfl
```

and Lean answered:

```
error: Not a definitional equality: the left-hand side
  2 + 2
is not definitionally equal to the right-hand side
  5
```

This is the most important thing in the lecture, so I will say it slowly. **The machine does not care that I am Nietzsche.** It does not care how confident I sound, how beautiful my German is, or how many people agree with me. That is a rare thing in philosophy, and a cruel one, and I have come to love it.

## 4. Propositions are things you can hold

Here is the one idea that makes Lean strange at first. In Lean, a claim is treated like a *type*, and a proof of it is like an *object of that type*.

Think of a type as a kind of thing. `ℕ` (the natural numbers 0, 1, 2, …) is a type, and `7` is an object of that type. In the same way, `2 + 2 = 4` is a type, and `rfl` is an object of it: a piece of evidence. To prove a claim is to *produce* such an object. A false claim like `2 + 2 = 5` is a type with nothing in it. No evidence can be built, so no proof can be given.

You do not have to believe this is the "real nature" of proof. Treat it as a way of writing that the machine can check.

## 5. Proofs as conversation: tactics

Short proofs can be written as one object, like `rfl`. Longer ones are written as a *conversation* with Lean. You write `by`, and then give instructions one at a time. Lean shows you what you still have to prove (your "goal") after each one. These instructions are called **tactics**.

A tiny example. Suppose we know `p` and we know `q`. We want `p and q`:

```lean
example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · exact hq
```

In words:

- `(hp : p)` means: "suppose we have evidence called `hp` that `p` is true." Same for `hq`.
- `constructor` says: "to prove *p and q*, I will prove each half." Lean now shows two goals: `p`, and `q`.
- `exact hp` says: "this goal is exactly what `hp` gives me." Done. The same for `q`.

That is all a tactic proof is: you break the claim into pieces, and you close each piece with something you already have. You have been doing this since your first logic class. The only difference is that here nobody lets you wave your hand.

## 6. Now the real question

We need four ingredients, and each one is a philosophical assumption, so I will name them out loud.

1. **A set of states**, called `α`. Think of each state as one complete arrangement of the world.
2. **Finitely many of them.** In Lean: `[Fintype α]`. This is my 1881 premise, "a fixed amount of force". *Nobody has shown the world satisfies it.*
3. **A law**, `f : α → α`, that takes the present state to the next one. This says the world is deterministic. *Also an assumption.*
4. **A starting state**, `x`.

Then `f^[n] x` means "apply the law `n` times, starting at `x`": the state of the world after `n` moments.

In 2026 I proved, in `NietzscheLean/EternalReturn.lean`, that some state comes back:

```lean
theorem eventually_periodic {α : Type*} [Finite α] (f : α → α) (x : α) :
    ∃ m n : ℕ, m < n ∧ f^[m] x = f^[n] x
```

Read the claim as: "there exist two moments `m` and `n`, with `m` before `n`, at which the world is in the same state." (`∃` means "there exists"; `∧` means "and".)

But look at *how* that proof works. It uses a pigeonhole fact from Mathlib, the large shared library of mathematics written for Lean: if you map **all** the natural numbers into a finite set, two of them must land in the same place. "All the natural numbers" is exactly the completed totality Aristotle refused. My first proof took infinite time as a finished whole and poured states into it. Aristotle would say: you have trusted your thinking.

## 7. Aristotle is enough

So for this lecture I wrote a second proof, which takes only what Aristotle allows: a finite number of steps.

```lean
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
```

Do not try to read every line yet. Read the **claim**, which is the second line. `Fintype.card α` is the number of states. The claim now says: the repetition happens at some moment `n` **no later than the number of states**.

And the idea of the proof is something a child can follow:

> Suppose there are 5 possible states. Watch the world for 6 moments: moment 0, 1, 2, 3, 4, 5. That is 6 moments and only 5 states. So two of those moments must show the same state.

That is the pigeonhole principle for *finitely* many pigeons: 6 pigeons, 5 holes. `Fin (Fintype.card α + 1)` in the code is just "the moments 0 up to the number of states", a finite list. Nothing infinite is used. Lean checked this proof on my computer (Lean 4.34.1, with Mathlib).

For those who want the gist of the remaining lines: `obtain` takes the two moments `a` and `b` that the pigeonhole gives us; `have` writes down facts we will need (each moment is in range, and the two are different); `rcases` splits into two cases, depending on which moment came first; `omega` is a tactic that settles simple arithmetic by itself.

So the answer to our question is: **Aristotle's "always another" is enough.** You never need to have all of time in your hand. You need only to keep taking one more moment, as many as there are states, plus one. The return, if it comes at all, comes inside a finite taking.

I find this beautiful, and a little humbling. Aristotle, who refused the completed infinite, is no enemy of my notebook argument. He is a better friend to it than my own proof was.

## 8. What the machine did *not* show

Now the cruelty, which I owe you, and which I owe myself first.

**It did not show the world has finitely many states.** That is premise 2. Lean took it as given because I wrote `[Fintype α]`. In the same file there is a theorem, `infinite_needed`, that shows what happens without it: on the natural numbers with "add one" as the law, nothing ever comes back. Drop finiteness and the return is gone. Aristotle's other sentence, that no magnitude exceeds every bound (206b20–24), would supply the premise *if* it were true of the world. Neither he nor I nor Lean has shown that it is.

**It did not show the return is a pure cycle back to my own birth.** This theorem says *some* state repeats, perhaps after a prelude. For "the whole play, da capo", the law must also be reversible. That is a separate theorem in the same file, `all_periodic`, and it needs a separate assumption.

**It did not touch *The Gay Science* §341.** That passage is not a lemma. It is a question put to a life: *Wie, wenn...?* What if? Would you throw yourself down and curse the demon, or answer, "never have I heard anything more divine"? No proof assistant can answer that for you. The finite-state theorem tells you under what conditions the demon would be telling the truth. It cannot tell you whether you could bear it.

Aristotle said, in a sentence he quotes in his lecture, that "to trust thinking is absurd, for the excess and the defect are not in the thing but in thinking" (III.8 208a14–15). Lean is the most disciplined form of thinking we have. It is still thinking. It proves *if this, then that*. The "if" is always yours.

## 9. One last line: counting what you assumed

At the bottom of the Lean file I wrote:

```lean
#print axioms EternalReturn.returns_within_card
```

Lean replied:

```
'EternalReturn.returns_within_card' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three basic assumptions Mathlib's logic sits on, and Lean lists which ones a proof used. (For `two_add_two`, it says the proof depends on none at all.) Aristotle asked in Lecture IV whether excluded middle should be assumed. Here you can see, by name, what was assumed. I know of no other place in philosophy where a thinker is made to print his debts at the end of every argument. I recommend the habit to you, with or without the machine.

## 10. Exercises (gentle)

1. Change `2 + 2 = 4` to `3 + 4 = 7` and check that `rfl` still works. Then try `3 + 4 = 8` and read the error slowly.
2. In plain English, without symbols: if a world has 10 states, by what moment at the latest must some state have repeated? Why?
3. Name one of the four ingredients in §6 that you think is *least* likely to be true of our world. Say why in three sentences.
4. Read *The Gay Science* §341 (it is half a page). Write one paragraph on why no theorem could answer its question.
5. (Harder.) Aristotle says a whole is "that outside which there is nothing". Is the list of moments `0` to `card α` a whole in his sense? Does it matter for the proof?

## Sources

- Aristotle likeness, Lecture VI, "The Infinite: Potential and Actual", in [aristotle-lectures](https://github.com/drewarrowood/aristotle-lectures) (`lectures/06-the-infinite.md`). Greek line numbers are as he gives them; I have not reopened the Greek for this lecture.
- Nietzsche, *Die fröhliche Wissenschaft* §341 (1882). The cosmological argument is from the unpublished notebooks (1881 onward); it is a hypothesis, not finished physics, and not a book of mine. *The Will to Power* is not a book I wrote.
- Lean files in this repository: `NietzscheLean/EternalReturn.lean` (commit `0be894b`: `eventually_periodic`, `all_periodic`, `infinite_needed`) and `NietzscheLean/Potential.lean` (new: `two_add_two`, `returns_within_card`). Checked with Lean 4.34.1 and Mathlib v4.34.1 on my computer, 6 December 2026. The `bad` example and the `constructor` example were checked in scratch files; the error text in §3 is copied from Lean's output.
