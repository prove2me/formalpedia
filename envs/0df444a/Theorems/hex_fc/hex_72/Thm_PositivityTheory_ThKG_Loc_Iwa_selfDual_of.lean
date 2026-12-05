-- Prove2me | Theorems.hex_fc.hex_72.Thm_PositivityTheory_ThKG_Loc_Iwa_selfDual_of
-- name    : PositivityTheory.ThKG.Loc.Iwa.selfDual_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:50:47.070694+00:00
-- url     : https://prove2.me/theorems/fc7247a1-db54-56f5-9804-50fa1fa0c033
-- title:
--   Iwa: self Dual of
-- statement:
--   The Iwa construction uses the self Dual of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/ExistsSelfDual.lean#L32-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/ExistsSelfDual.lean#L32-L65

import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_b8.hex_71.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasFrame
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSubConjNotMem
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_2f.hex_09.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_ExistsSelfDual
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Iwa
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels PositivityTheory.ThK PositivityTheory.ThKH.Iwas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}

theorem PositivityTheory.ThKG.Loc.Iwa.selfDual_of {J₀ : Matrix (Fin n) (Fin n) E} (hd : J₀.det ≠ 0) {L : Submodule (𝓞 E) (Fin n → E)}
    (hL : L.IsLattice E) (h1 : ∀ y ∈ L, ∀ x ∈ L, inclR (Fv F v) (hE σ J₀ x y) ∈ intLoc F E v) {s : 𝓞 F} (hs : s ∉ v.asIdeal)
    (h2 : ∀ y ∈ SelfDual.dualGlob σ J₀ L, algebraMap F E s • y ∈ L) : IsSelfDualAt σ J₀ L v := by sorry
