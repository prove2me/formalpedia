-- Prove2me | Definitions.hex_b2.hex_cf.Def_CityMD
-- name    : CityMD
-- status  : Definition
-- author  : @axhoover
-- created : 2026-11-30T23:49:08.348967+00:00
-- url     : https://prove2.me/theorems/b2cf7abb-7410-54df-9aac-450cb7e02ed7
-- title:
--   Merkle–Damgård, Merkle trees and the cascade: oracle programs, advantages, MD-strengthening padding
-- statement:
--   Oracle programs (run, trace, query count), uniform probability, collision and PRF advantages, the Merkle–Damgård hash with a padding, suffix-free paddings, MD-strengthening (SHA-2 style) padding into $w$-bit blocks, Merkle trees of depth $d$, and the cascade on nonempty messages of at most $\ell$ blocks with prefix-free distinguishers. Builds on the catalog definition `Cryptography.MerkleDamgard.hash`.

import Mathlib
import Definitions.hex_fd.hex_4f.Def_Cryptography_MerkleDamgard

/-!
# Cryptology City: Merkle–Damgård and hash domain extension

Finite, concrete-security model, built on the catalog's
`Cryptography.MerkleDamgard.hash f iv bs` (fold of `f : S → B → S` over `bs`).

* `OComp Q R α`: deterministic adaptive oracle programs with queries in `Q`,
  answers in `R`, output in `α`. `run O` executes against oracle `O`,
  `trace O` lists the queries made and `queries O` counts them.
* Keys are uniform over a finite type; adversaries are deterministic
  (a randomized adversary is an average of deterministic ones).
-/

namespace CityMD

open Cryptography.MerkleDamgard

/-- Deterministic adaptive oracle programs. -/
inductive OComp (Q R : Type) (α : Type) : Type
  | pure : α → OComp Q R α
  | query : Q → (R → OComp Q R α) → OComp Q R α

namespace OComp
variable {Q R α : Type}

/-- Run a program against oracle `O`. -/
def run (O : Q → R) : OComp Q R α → α
  | pure a => a
  | query q k => run O (k (O q))

/-- The queries made when run against `O`, in order. -/
def trace (O : Q → R) : OComp Q R α → List Q
  | pure _ => []
  | query q k => q :: trace O (k (O q))

/-- Number of oracle calls when run against `O`. -/
def queries (O : Q → R) (A : OComp Q R α) : ℕ := (A.trace O).length

end OComp

/-- Probability of an event over a uniform element of a finite type. -/
noncomputable def prob {Ω : Type} [Fintype Ω] (E : Ω → Prop) : ℝ :=
  by classical exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Collision advantage of `A` against a keyed family `F`: the probability over
a uniform key `k` that `A k` is a pair of distinct inputs with `F k` equal. -/
noncomputable def advCR {K X Y : Type} [Fintype K] (F : K → X → Y)
    (A : K → X × X) : ℝ :=
  prob fun k => (A k).1 ≠ (A k).2 ∧ F k (A k).1 = F k (A k).2

/-- PRF advantage of a distinguisher `D` against a keyed family `F`:
real oracle `F k` for a uniform key `k`, ideal oracle a uniform random function. -/
noncomputable def advPRF {K X Y : Type} [Fintype K] [Fintype X] [DecidableEq X]
    [Fintype Y] (F : K → X → Y) (D : OComp X Y Bool) : ℝ :=
  |prob (fun k => D.run (F k) = true) - prob (fun ρ : X → Y => D.run ρ = true)|

/-! ## Merkle–Damgård with padding -/

/-- The compression function `f` as an oracle on pairs. -/
def uncurried {S B : Type} (f : S → B → S) : S × B → S := fun p => f p.1 p.2

/-- The Merkle–Damgård hash of message `m` with padding `pad`. -/
def mdHash {S B M : Type} (f : S → B → S) (iv : S) (pad : M → List B) (m : M) : S :=
  hash f iv (pad m)

/-- A padding is suffix-free if the padding of a message is never a suffix of
the padding of a different message (in particular it is injective). -/
def SuffixFree {M B : Type} (pad : M → List B) : Prop :=
  ∀ m m', m ≠ m' → ¬ pad m <:+ pad m'

/-- `n` as an `ℓ`-bit big-endian string. -/
def bitsBE (ℓ n : ℕ) : List Bool :=
  (List.range ℓ).reverse.map fun i => n.testBit i

/-- Cut a bit string into consecutive `w`-bit blocks (a final partial block,
if any, is dropped; `shaPad` below always produces a multiple of `w` bits). -/
def blocks (w : ℕ) (l : List Bool) : List (Fin w → Bool) :=
  (List.range (l.length / w)).map fun i j => l.getD (i * w + j) false

/-- MD-strengthening (SHA-2 style) padding into `w`-bit blocks: append `1`, then
the fewest `0`s making the length `≡ w - ℓ (mod w)`, then the message length as
an `ℓ`-bit big-endian string; then cut into consecutive `w`-bit blocks. -/
def shaPad (w ℓ : ℕ) (m : List Bool) : List (Fin w → Bool) :=
  blocks w (m ++ [true] ++ List.replicate ((w - (m.length + 1 + ℓ) % w) % w) false ++
    bitsBE ℓ m.length)

/-! ## Merkle trees -/

/-- Merkle tree hash of `2 ^ d` leaves with node function `g`. -/
def tree {S : Type} (g : S → S → S) : (d : ℕ) → (Fin (2 ^ d) → S) → S
  | 0, x => x 0
  | d + 1, x =>
      g (tree g d fun i => x ⟨i, by have := i.2; rw [pow_succ]; omega⟩)
        (tree g d fun i => x ⟨2 ^ d + i, by have := i.2; rw [pow_succ]; omega⟩)

/-! ## The cascade -/

/-- Nonempty messages of at most `ℓ` blocks: a length `n + 1 ≤ ℓ` and the blocks. -/
abbrev Msg (B : Type) (ℓ : ℕ) : Type := Σ n : Fin ℓ, (Fin (n.val + 1) → B)

/-- The blocks of a message, as a list. -/
def Msg.toList {B : Type} {ℓ : ℕ} (x : Msg B ℓ) : List B := List.ofFn x.2

/-- The cascade of `f : K → B → K` keyed by its initial value:
`cascade f k x = hash f k x.toList`. -/
def cascade {K B : Type} {ℓ : ℕ} (f : K → B → K) (k : K) (x : Msg B ℓ) : K :=
  hash f k x.toList

/-- `D` never makes a query that is a proper prefix of another of its queries,
against any oracle. Repeated queries are allowed. -/
def PrefixFree {B Y α : Type} {ℓ : ℕ} (D : OComp (Msg B ℓ) Y α) : Prop :=
  ∀ O : Msg B ℓ → Y, ∀ x ∈ D.trace O, ∀ y ∈ D.trace O,
    x.toList <+: y.toList → x.toList = y.toList

end CityMD


