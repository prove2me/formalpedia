-- Prove2me | Theorems.hex_ee.hex_0a.Thm_P2M_GlobalTheory_CompanionTheory_SW_RmulPF_rmul_one__2987c0f8c03d
-- name    : P2M_GlobalTheory_CompanionTheory_SW_RmulPF_rmul_one__2987c0f8c03d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:11:56.520875+00:00
-- url     : https://prove2.me/theorems/ee0ac770-f5b9-5994-a2bc-e63d19d455b2
-- title:
--   P2 M Global Theory Companion Theory SW Rmul PF rmul one  2987c0f8c03d: P2 M Global Theory Companion Theory SW Rmul PF rmul one  2987c0f8c03d
-- statement:
--   The P2 M Global Theory Companion Theory SW Rmul PF rmul one  2987c0f8c03d construction uses the P2 M Global Theory Companion Theory SW Rmul PF rmul one  2987c0f8c03d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RightMultiplicationEulerProduct.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/RightMultiplicationEulerProduct.lean#L84-L86

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_df.hex_c7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LinearChangeEulerProductStatement
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_b9.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyReal
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_5a.hex_ff.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RightMultiplicationEulerProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RmulPF
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] {d : ℕ} (b : Module.Basis (Fin d) F E)
  (R : Type) [CommRing R] [Algebra F R]

theorem P2M_GlobalTheory_CompanionTheory_SW_RmulPF_rmul_one__2987c0f8c03d {n M : ℕ} (X : Fin n → Fin M → R ⊗[F] E) : rmul R X 1 = X := by sorry

alias «GlobalTheory».«CompanionTheory».«SW».«RmulPF».«rmul_one'» := P2M_GlobalTheory_CompanionTheory_SW_RmulPF_rmul_one__2987c0f8c03d
