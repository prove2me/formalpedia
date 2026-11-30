-- Prove2me | Theorems.hex_e5.hex_ba.Thm_Formalism_MainNotions_UnusedSlot80_PhiPowers_chain
-- name    : Formalism.MainNotions.UnusedSlot80.PhiPowers.chain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:02:06.315651+00:00
-- url     : https://prove2.me/theorems/e5ba1483-7eab-5fe9-8a30-67a6e40f6478
-- title:
--   Phi Powers: chain
-- statement:
--   The Phi Powers construction uses the chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpsLetOfWin.lean#L35-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpsLetOfWin.lean#L35-L72

import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.PhiPowers
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.UnusedSlot80.PhiPowers.chain (hs : W.s = 1) (T : LocLat G Qp LL O) {M h : ZMod n → ℕ}
    (h5 : Formalism.MainNotions.DeltaInvariantLattices.p5 W T M h) (c : ZMod n) (Gb j : ℕ)
    (hM : ∀ k : ℕ, 1 ≤ k → k ≤ j → M (c + (k : ZMod n)) ≤ Gb) (x : W.DD T) (hx : x ∈ W.N T)
    (hxc : (letE c : LetA O n) • x = x) :
    ∀ k, k ≤ j → (∏ s ∈ Finset.range k, ((W.φA ^ s) W.q) ^ Gb) • ((W.φD T) ^ k) x ∈ W.N T := by sorry
