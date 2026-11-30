-- Prove2me | Theorems.hex_f1.hex_68.Thm_GlobalTheory_CompanionTheory_Sa2Prod_mat_truncHA
-- name    : GlobalTheory.CompanionTheory.Sa2Prod.mat_truncHA
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:13:33.379782+00:00
-- url     : https://prove2.me/theorems/f16839b9-0e88-51d6-b998-6c986e9822ff
-- title:
--   Sa2 Prod: mat trunc HA
-- statement:
--   The Sa2 Prod construction uses the mat trunc HA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean#L226-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PlaneStrongApproxProduct.lean#L226-L230

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Sa2Prod
open GlobalTheory.Published.StrongApprox
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.Sa2Prod.mat_truncHA (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) {d : AF F}
    (hd : algebraMap (AF F) (AF F ⊗[F] E) d * algebraMap (AF F) (AF F ⊗[F] E) d =
      algebraMap (AF F) (AF F ⊗[F] E) d) (g : HA (AF F) σ J) :
    ((HA.mat (AF F) σ J (truncHA σ J hd g)).1 : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)) =
      trunc (algebraMap (AF F) (AF F ⊗[F] E) d) (HA.mat (AF F) σ J g).1 := by sorry
