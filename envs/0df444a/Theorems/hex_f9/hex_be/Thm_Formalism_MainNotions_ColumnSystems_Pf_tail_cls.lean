-- Prove2me | Theorems.hex_f9.hex_be.Thm_Formalism_MainNotions_ColumnSystems_Pf_tail_cls
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tail_cls
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T03:06:43.506896+00:00
-- url     : https://prove2.me/theorems/f9be5892-bf31-579a-a62e-29e0c9f700ae
-- title:
--   Pf: tail cls
-- statement:
--   The Pf construction uses the tail cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MultidegAdd.lean#L238-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MultidegAdd.lean#L238-L272

import Definitions.hex_3c.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestRawTail1Of
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {w : O} {mm : ℝ} {n o : ℕ} {σ : RHH O X}

theorem Formalism.MainNotions.ColumnSystems.Pf.tail_cls (hw : w ≠ 0) {f sg : RHH O X} {od : ℕ} {dg : X.TT × Bool → ℕ} (hf : IsFac w f od sg)
    (hH : ∀ m ∈ sg.support, ndM X m = od) (hL : lift1 X O w f ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) dg)
    (hS : sg ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) dg) :
    TCls w dg od 1 (C ((algebraMap O (KK O) w ^ od)⁻¹) * lift1 X O w f - sg) := by sorry
