-- Prove2me | Definitions.hex_fd.hex_6b.Def_BorelGraphMissionWords
-- name    : BorelGraphMissionWords
-- status  : Definition
-- author  : @username
-- created : 2026-12-07T08:12:38.715028+00:00
-- url     : https://prove2.me/theorems/fd6bf6c8-ba57-57c7-a9b0-81cccb4aef20
-- title:
--   Finite words for bounded-outdegree recoloring
-- statement:
--   Models the ordered finite-field planes, the periodic run words and their block expansions.
-- source:
--   Ruijun Wang, A subquadratic bound for Borel coloring of digraphs of bounded out-degree (supplied manuscript), §§2–3

import Definitions.hex_ac.hex_2b.Def_BorelGraphMissionCore
import Mathlib.Data.ZMod.Basic



namespace BorelGraphMission

universe u


abbrev Word (A : Type u) (n : ℕ) := Fin n → A


def CommonSubsequence {A : Type u} {m n : ℕ} (U : Word A m) (V : Word A n) (r : ℕ) : Prop :=
  ∃ i : Fin r → Fin m, ∃ j : Fin r → Fin n,
    StrictMono i ∧ StrictMono j ∧ ∀ q, U (i q) = V (j q)


def WeakTargetMatch {A : Type u} {m n : ℕ} (U : Word A m) (V : Word A n) (r : ℕ) : Prop :=
  ∃ i : Fin r → Fin m, ∃ j : Fin r → Fin n,
    StrictMono i ∧ Monotone j ∧ ∀ q, U (i q) = V (j q)


def planeWord (p : ℕ) (label : ZMod p × ZMod p) :
    Word (ZMod p × ZMod p × ZMod p) (p ^ 2) := fun i =>
  let t := label.1
  let a := label.2
  let x : ZMod p := (i.val % p : ℕ)
  let key : ZMod p := (i.val / p : ℕ)
  let y := key - 2 * t * x
  let z := a - t ^ 2 * x - t * y
  (x, y, z)





def runLength (B i : ℕ) : ℕ := (4 * B) ^ i


def runWordLength (B k : ℕ) : ℕ := B * runLength B (k - 1)


def runWord (B k : ℕ) (hB : 0 < B) (i : Fin k) : Word (Fin B) (runWordLength B k) :=
  fun j => ⟨(j.val / runLength B i.val) % B, Nat.mod_lt _ hB⟩





def planeLabel (p : ℕ) (i : Fin (p ^ 2)) : ZMod p × ZMod p :=
  ((i.val / p : ℕ), (i.val % p : ℕ))


def expandedWord (p k : ℕ) (hp : 0 < p) (i : Fin k) :
    Word (ZMod p × ZMod p × ZMod p) (runWordLength (p ^ 2) k * p ^ 2) := fun j =>
  have hB : 0 < p ^ 2 := pow_pos hp 2
  let outer : Fin (runWordLength (p ^ 2) k) :=
    ⟨j.val / p ^ 2, (Nat.div_lt_iff_lt_mul hB).2 j.isLt⟩
  let inner : Fin (p ^ 2) := ⟨j.val % p ^ 2, Nat.mod_lt _ hB⟩
  planeWord p (planeLabel p (runWord (p ^ 2) k hB i outer)) inner




end BorelGraphMission


