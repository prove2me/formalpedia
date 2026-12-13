-- Prove2me | Theorems.hex_fd.hex_26.Thm_Erdos910_Rudin_Plane_stepB
-- name    : Erdos910.Rudin.Plane.stepB
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:22.574195+00:00
-- url     : https://prove2.me/theorems/fd269d5e-edb7-5dd0-9649-5066948d1a18
-- title:
--   The B-step of Lemma 3
-- statement:
--   Here $I$ is Rudin's indecomposable continuum in the plane, the intersection of the nested chains of 2-cells $\Gamma_0, \Gamma_1, \dots$ (`Q.I`), and $a, b, c$ are its three special points. Assume hypothesis (2) of Lemma 3. In the construction of Lemma 3, every state satisfying the invariant can be refined to one that handles $(m, k)$ (`BTask`): either $H_U$ misses the $m$-th rational interval $\Omega_m$, or slot $m$ holds a chosen point and some leaf with nonempty heights inside $\Omega_m$ lies within distance $1/(k+1)$ of it.
--
--   _Role:_ makes $T$ come close to $B$ everywhere.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/Problem910/Rudin/Continuum/L3Step.lean#L238-L322

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Rudin_Continuum_L3Step

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
variable (A B : Set E) (U : Section Q) (r : ℝ) (Ω : ℕ → ℝ × ℝ)
variable {A B U r Ω}

theorem Erdos910.Rudin.Plane.stepB (h2 : ∀ W : Section Q, (W.carrier ∩ B).Nonempty → ∃ (X : Section Q) (S : Set E),
      X.IsStrip W ∧ IsSeparator Q.I S ∧ Disjoint S A ∧ X ∈ Q.G S ∧
      ∀ U ∈ Q.G S, (U.carrier ∩ B).Nonempty)
    {st : St} (hI : Inv A B U r Ω st) (m k : ℕ) :
    ∃ st', Inv A B U r Ω st' ∧ Rel st st' ∧ BTask U Ω m k st' := by sorry
