-- Prove2me | Theorems.hex_e1.hex_d7.Thm_Formalism_MainNotions_WachCoordinates_Br_primBase_of
-- name    : Formalism.MainNotions.WachCoordinates.Br.primBase_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:53:36.813834+00:00
-- url     : https://prove2.me/theorems/e1d776a4-4178-55b2-9a70-6acd774936f9
-- title:
--   Br: prim Base of
-- statement:
--   The Br construction uses the prim Base of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingConditionOfDeltaInvariants.lean#L359-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingConditionOfDeltaInvariants.lean#L359-L369

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
variable [IsDomain O]

theorem Formalism.MainNotions.WachCoordinates.Br.primBase_of (hR : Ring9 W) (hγ : W.gamK = W.gam) (h3 : 3 ≤ PD.p) {ϖ : O} {eO : ℕ}
    (he : 1 ≤ eO) (hass : Associated (((PD.p : ℕ) : O)) (ϖ ^ eO))
    (hcomp : IsAdicComplete (Ideal.span {(((PD.p : ℕ) : O))}) O) :
    Formalism.ExponentWindows.E.PrimBase (baseIdOf hR).Bs ϖ eO := by sorry
