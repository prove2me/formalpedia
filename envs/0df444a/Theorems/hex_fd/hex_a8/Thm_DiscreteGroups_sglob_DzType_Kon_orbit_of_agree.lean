-- Prove2me | Theorems.hex_fd.hex_a8.Thm_DiscreteGroups_sglob_DzType_Kon_orbit_of_agree
-- name    : DiscreteGroups.sglob.DzType.Kon.orbit_of_agree
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:34:53.879312+00:00
-- url     : https://prove2.me/theorems/fda85e7b-3ca7-5b9a-9953-7c8bbd2b72fc
-- title:
--   Kon: orbit of agree
-- statement:
--   The Kon construction uses the orbit of agree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/OrbitOfAgree.lean#L31-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/OrbitOfAgree.lean#L31-L121

import Mathlib
import Definitions.hex_17.hex_59.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsElliptic
import Definitions.hex_50.hex_00.Def_Development_DiscreteGroups_GlobalIrreducibility_OrbitOfAgree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.Published
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {g : ℕ} [Fact g.Prime] {n : ℕ} {K : Type} [Field K] [Algebra (ZMod g) K]

theorem DiscreteGroups.sglob.DzType.Kon.orbit_of_agree (hn : 2 ≤ n) (hbig : 16 * n ^ 2 < g) (hK : Nat.card K = g ^ n) (θ θ' : Kˣ →* ℂˣ)
    (hθ : IsRegularChar g n θ)
    (h : ∀ z : Kˣ, (∃ y : Gn g n, Irreducible (y : Mt g n).charpoly ∧ aeval (z : K) (y : Mt g n).charpoly = 0) →
      fo g n θ z = fo g n θ' z) : ∃ i < n, θ' = θ ^ g ^ i := by sorry
