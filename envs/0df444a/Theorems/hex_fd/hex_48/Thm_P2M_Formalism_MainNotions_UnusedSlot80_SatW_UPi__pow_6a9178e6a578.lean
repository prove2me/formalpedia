-- Prove2me | Theorems.hex_fd.hex_48.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_UPi__pow_6a9178e6a578
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_SatW_UPi__pow_6a9178e6a578
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:06:44.151407+00:00
-- url     : https://prove2.me/theorems/fd48655a-beab-5f40-8e53-3196ee189de2
-- title:
--   P2 M Formalism Main Notions Unused Slot80 Sat W UPi  pow 6a9178e6a578: P2 M Formalism Main Notions Unused Slot80 Sat W UPi  pow 6a9178e6a578
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 Sat W UPi  pow 6a9178e6a578 construction uses the P2 M Formalism Main Notions Unused Slot80 Sat W UPi  pow 6a9178e6a578 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L245-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SaturationUnramifiedOfRingCondition.lean#L245-L259

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}

theorem P2M_Formalism_MainNotions_UnusedSlot80_SatW_UPi__pow_6a9178e6a578 (W : LocWach PD LL O v n)
    (h3 : ∃ w : (LetA O n)ˣ, W.π₀ = (w : LetA O n) * letπ ^ (PD.p - 1))
    (h6 : ∃ w : (LetA O n)ˣ, W.φA W.π₀ = (w : LetA O n) * W.π₀ * (W.π₀ + ((PD.p : ℕ) : LetA O n)) ^ (PD.p - 1))
    (s : ℕ) : UPi PD.p ((W.φA ^ s) W.π₀) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«SatW».«UPi_φpow» := P2M_Formalism_MainNotions_UnusedSlot80_SatW_UPi__pow_6a9178e6a578
