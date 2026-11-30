-- Prove2me | Theorems.hex_ea.hex_f9.Thm_Formalism_MainNotions_WachCoordinates_Br_ground_of
-- name    : Formalism.MainNotions.WachCoordinates.Br.ground_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:53:14.247127+00:00
-- url     : https://prove2.me/theorems/eaf9e729-139f-5e95-9c0c-d6bffa57cb3c
-- title:
--   Br: ground of
-- statement:
--   The Br construction uses the ground of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingConditionOfDeltaInvariants.lean#L471-L480
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RingConditionOfDeltaInvariants.lean#L471-L480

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

theorem Formalism.MainNotions.WachCoordinates.Br.ground_of [IsDomain O] [IsDiscreteValuationRing O] (hR : Ring9 W) (hs : W.s = 1)
    (h3 : 3 ≤ PD.p) (hV : ValRing O v)
    (hcomp : IsAdicComplete (Ideal.span {(((PD.p : ℕ) : O))}) O) :
    ∃ (ϖ : O) (eO : ℕ) (x : Oˣ), Irreducible ϖ ∧ Formalism.ExponentWindows.E.PrimBase (baseIdOf hR).Bs ϖ eO ∧
      ((W.χΓ W.gam : Oˣ) : O) = 1 + ((baseIdOf hR).Bs.ℓ : O) * (x : O) := by sorry
