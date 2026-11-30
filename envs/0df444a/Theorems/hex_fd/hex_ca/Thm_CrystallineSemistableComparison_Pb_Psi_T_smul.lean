-- Prove2me | Theorems.hex_fd.hex_ca.Thm_CrystallineSemistableComparison_Pb_Psi_T_smul
-- name    : CrystallineSemistableComparison.Pb.Psi.T_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:29:01.180845+00:00
-- url     : https://prove2.me/theorems/fdca9f52-1b82-5370-8611-198ceb14da46
-- title:
--   Psi: T smul
-- statement:
--   The Psi construction uses the T smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/TLTensor.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/FrobeniusWittActions/TLTensor.lean#L23-L23

import Mathlib
import Definitions.hex_8b.hex_43.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_PsiApply
import Definitions.hex_a0.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TracePairingSmulLeftStatement
import Definitions.hex_13.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TracePairingSmulDualStatement
import Definitions.hex_08.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TracePairingGaloisEquivariantStatement
import Definitions.hex_f1.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TracePairingFrobeniusCompatStatement
import Definitions.hex_86.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TracePairingLTensorNaturalityStatement
import Definitions.hex_ac.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TracePairingBasisEvalStatement
import Definitions.hex_e1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEvalFixedOfFixedStatement
import Definitions.hex_0d.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TLTensor
import Theorems.hex_9e.hex_15.Thm_GlobalTheory_CompanionTheory_FrobPairing_T_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Psi
variable {W A C₀ : Type} [CommRing W] [CommRing A] [CommRing C₀] [Algebra W A]
  {K₀ : Type} [Field K₀] [Algebra W K₀] {L : Type 1} [AddCommGroup L] [Module W L]
  (c : A →+* C₀) (k : K₀ →+* C₀) (hk : ∀ w : W, k (algebraMap W K₀ w) = c (algebraMap W A w))

theorem CrystallineSemistableComparison.Pb.Psi.T_smul (f : Module.Dual K₀ (K₀ ⊗[W] L)) (a : A) (z : A ⊗[W] L) : T c k hk f (a • z) = c a * T c k hk f z := by sorry
