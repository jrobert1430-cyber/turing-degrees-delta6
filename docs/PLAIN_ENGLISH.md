# Plain-English Guide: Describing an Unsolvable Problem Using Nothing but "Harder Than"

## The map

Some yes/no questions about whole numbers can be settled by a computer program; most cannot. To compare the ones that cannot, imagine a computer with a hotline to an *oracle* that answers every instance of some problem B for free. If that computer can then solve problem A, we write A ≤ B: "A is no harder than B." Problems that are each no harder than the other are lumped together into one **Turing degree**. Picture each degree as a dot, with an arrow wherever ≤ holds.

- The bottom dot, **0**, holds everything an ordinary computer can solve.
- **0′** holds the Halting Problem: will this program ever stop?
- **0″, 0‴, …** each hold the halting problem *for machines that already have the previous oracle*. A degree is called **arithmetic** if it lies below one of these.

The map is not a ladder. There are as many dots as real numbers, most pairs are incomparable, and infinitely many dots sit strictly between 0 and 0′.

## The question

Erase every label. Keep only the dots and the arrows. Can you still single out one particular dot, say 0′, by a sentence that mentions nothing except arrows?

"Sentence" has a precise meaning here. You may say "for every dot…" and "there is a dot…", you may compare dots with ≤, and that is all. No mention of programs, oracles, or numbers. A dot is **definable** if some such sentence is true of that dot and no other.

## Counting rounds

Read a sentence as a game. "There is" is a move by a Prover; "for every" is a move by a Skeptic. Several moves in a row by the same player count as one **round**. The sentence is true exactly when the Prover can always win.

- **Π₁** means one round, Skeptic only. *"Every dot is at or above mine"* is Π₁, and it defines 0.
- **Σ₂** means two rounds, Prover first. **Π₂** is two rounds, Skeptic first.
- **Δ₆** means there is a six-round description starting with the Prover *and* another starting with the Skeptic.

Fewer rounds means a simpler description. The number of rounds, not the length of the sentence, is what logicians measure.

## What changed in 2026

A **symmetry** of the map is a way of moving dots around that preserves every arrow. If a symmetry moved some dot, no arrow-only sentence could tell that dot from where it landed, so the dot would be indefinable. Whether any symmetry exists besides "leave everything where it is" was open for decades.

In autumn 2026 OpenAI announced a proof that there is none: the map is **rigid**. A 2005 theorem of Slaman and Woodin says rigidity is equivalent to something much stronger, which makes every arithmetic degree definable. (A few dots, including 0′, were already known to be definable by other means.)

That left the question of *how many rounds*. Reading the count off the Slaman–Woodin argument gave 20 (Kjos-Hanssen, December 2026), then 11. This repository argues for **6, in both starting orders**, for every arithmetic degree — and shows that **2 rounds starting with the Prover is never enough** for any dot other than 0. (Everything between 2 rounds Skeptic-first and 6 rounds remains open.)

## Why a sentence about arrows can talk about programs at all

The sentence cannot say "Halting Problem." Instead it says, roughly:

> There are a few dozen dots which, read as a code, describe a small self-contained world of problems in which the recipe for the Halting Problem has been carried out, together with a **dictionary** matching each problem in that world to a dot on the map — and the dictionary is truthful. My dot is the one the dictionary assigns to that recipe.

Everything hard is hidden in "read as a code" and "is truthful." Four ideas keep those cheap.

## The four ideas

**1. One challenge round instead of three.** How do you force a dictionary to be truthful? Slaman and Woodin's test: the Skeptic names any dot; the Prover must produce a bigger world and bigger dictionary covering it, agreeing with the old one — and this must be repeatable three times in a row. We argue once suffices. A dictionary that survives one such challenge for *every* dot can be stitched, using a countability argument, into a symmetry of the whole map. Rigidity says the only symmetry is the trivial one, so the dictionary sends every problem to its own degree.

**2. Two dots fence off a region.** Any countable, downward-closed region of the map closed under combining two problems equals "everything below both a and b" for a suitable pair of dots (Spector, 1956). So "this dot is in the region" costs no rounds.

**3. Arithmetic by lookup, with an anti-cheat rule.** The small world needs numbers and facts about programs. We pre-store every needed fact as an arrow pattern among dots that have nothing but 0 beneath them, arranged so each fact has a one-round test for "true" and a separate one-round test for "false." A cheater could try to supply fake numbers — an "infinite" number that passes all finite checks. An extra rule, using the fences from idea 2, makes that impossible: the only number systems that pass are the genuine one.

**4. The one-time-pad bridge.** The dictionary itself must be written in arrows. The standard method costs three rounds per lookup, which pushes the total to 7 or 8. Ours costs two. Each entry is stored scrambled: the answer XOR a random-looking key. The key for entry k is hidden in a table that can only be read by someone already holding dot k. Holding dot k unlocks exactly its own key, and the key unscrambles exactly its own answer.

**The count.** The checklist "this code describes a valid world with a valid dictionary" takes 3 rounds. The challenge "for every dot, there is an extension" adds 2. Choosing the world adds 1. Saying "*some* world passing the test assigns my dot" starts with the Prover; saying "*every* world passing the test assigns my dot" starts with the Skeptic. Both work, because every world that passes is truthful and at least one passes.

## How sure is this? Four tiers

1. **Borrowed.** Everything rests on the 2026 rigidity theorem and on published theorems of Spector (1956), Lerman (1971), Lachlan–Lebeuf (1976), Matiyasevich–Robinson–Davis–Putnam (1970), Kleene–Post / Lerman–Shore, and Slaman–Woodin (2005). If rigidity fell, so would the upper bound.
2. **Checked by computer, unconditionally.** The complete closed sentence itself (`PhiSigma6_d` and `PhiPi6_d`, parameterized only by the fixed polynomial equations from MRDP 1970, with zero open formula slots): Lean 4 confirms that every clause is literally built from ≤, that the whole sentence needs at most six rounds in either order, and that `x` is its sole free variable. Lean also checks the binary/ternary lookup-table closure, isomorphism soundness, and one combinatorial step of idea 4 as stand-alone facts.
3. **Checked by computer, but only as "if… then."** Idea 1, the anti-cheat standardness argument, and the two-round lower bound are verified as deductions *from* the borrowed theorems, which are typed in as explicit assumptions rather than proved from scratch. Those assumptions carry most of the mathematical weight.
4. **On paper only.** That the bridge of idea 4 never returns a wrong answer (Lemma 2.2's forcing proof); that an honest world really exists and passes the test (`hWitness`); that the two-round lower bound produces continuum-many solutions; and the formal bridge proving that the sentence Lean counted means what the mathematics says when evaluated in the actual ordering of Turing degrees. No specialist has refereed any of this yet.

So: the count of six is solid *as a machine-checked property of a complete formal sentence*. That this sentence actually defines the intended Turing degree in $(\mathcal{D}, \le_T)$ is a mathematical claim awaiting independent review.
