-- Prove2me | Theorems.hex_e9.hex_4a.Thm_P2M_GlobalTheory_MixedLagrXW_gram__x_e4acdbf9a6aa
-- name    : P2M_GlobalTheory_MixedLagrXW_gram__x_e4acdbf9a6aa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:03:37.045713+00:00
-- url     : https://prove2.me/theorems/e94a014a-2bed-5865-bd82-96056fe0cc0b
-- title:
--   P2 M Global Theory Mixed Lagr XW gram  x e4acdbf9a6aa: P2 M Global Theory Mixed Lagr XW gram  x e4acdbf9a6aa
-- statement:
--   The P2 M Global Theory Mixed Lagr XW gram  x e4acdbf9a6aa construction uses the P2 M Global Theory Mixed Lagr XW gram  x e4acdbf9a6aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairAdaptedPlanes.lean#L81-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairAdaptedPlanes.lean#L81-L87

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_db.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDescendsAlongAdaptedPlane
import Definitions.hex_ca.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairAdaptedPlanes
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixedLagrXW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
  {H : Plane E n n₁} {H' : Plane E d d₁} {j₀ j₁ i₀ i₁ : ℕ}
open GlobalTheory.MixedLagrX

theorem P2M_GlobalTheory_MixedLagrXW_gram__x_e4acdbf9a6aa {k k₁ : ℕ} {Y : Spc F E k} {Y₁ : Spc F E k₁} {G : Plane E k k₁} {a b : ℕ} (hG : G.IsAdapted σ B Y Y₁ a b) :
    G.ιᵀ * Y.J * (Matrix.replicateCol Unit G.x).map σ = 0 := by sorry

alias «GlobalTheory».«MixedLagrXW».«gram_ιx» := P2M_GlobalTheory_MixedLagrXW_gram__x_e4acdbf9a6aa
