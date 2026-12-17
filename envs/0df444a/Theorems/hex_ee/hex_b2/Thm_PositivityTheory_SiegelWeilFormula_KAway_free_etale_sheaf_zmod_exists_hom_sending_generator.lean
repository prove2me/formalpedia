-- Prove2me | Theorems.hex_ee.hex_b2.Thm_PositivityTheory_SiegelWeilFormula_KAway_free_etale_sheaf_zmod_exists_hom_sending_generator
-- name    : PositivityTheory.SiegelWeilFormula.KAway.free_etale_sheaf_zmod_exists_hom_sending_generator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:45:06.224716+00:00
-- url     : https://prove2.me/theorems/eeb2c49b-bad0-584d-997a-54ac14cab886
-- title:
--   KAway: free etale sheaf zmod exists hom sending generator
-- statement:
--   The KAway construction uses the free etale sheaf zmod exists hom sending generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AwayActions/Imports.lean#L12-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AwayActions/Imports.lean#L12-L123

import Definitions.hex_02.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_AlgebraMapAEInjective
import Definitions.hex_25.hex_f2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_Imports
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KAway
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.KAway.free_etale_sheaf_zmod_exists_hom_sending_generator (hcm : IsCMExt F E σ) {n : ℕ} (ε : ℤ) (hε : ε * ε = 1)
    (X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)) (hX : IsUnit X.det) (e : AF F) (he : e * e = e)
    (heA : e • X.toBlocks₁₁ = e • (1 : Matrix (Fin n) (Fin n) (AE F E))) :
    ∃ t : Matrix (Fin n) (Fin n) (AE F E), tᵀ + ((ε : ℤ) : AE F E) • t.map (cA σ) = 0 ∧ e • t = 0 ∧
      IsUnit (X.toBlocks₁₁ - t * X.toBlocks₂₁).det := by sorry
