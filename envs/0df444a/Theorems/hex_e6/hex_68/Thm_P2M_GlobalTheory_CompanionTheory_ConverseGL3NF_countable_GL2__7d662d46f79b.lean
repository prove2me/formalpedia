-- Prove2me | Theorems.hex_e6.hex_68.Thm_P2M_GlobalTheory_CompanionTheory_ConverseGL3NF_countable_GL2__7d662d46f79b
-- name    : P2M_GlobalTheory_CompanionTheory_ConverseGL3NF_countable_GL2__7d662d46f79b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:38.671428+00:00
-- url     : https://prove2.me/theorems/e6684baa-bc44-5490-b59f-00db04889dd9
-- title:
--   P2 M Global Theory Companion Theory Converse GL3 NF countable GL2  7d662d46f79b: P2 M Global Theory Companion Theory Converse GL3 NF countable GL2  7d662d46f79b
-- statement:
--   The P2 M Global Theory Companion Theory Converse GL3 NF countable GL2  7d662d46f79b construction uses the P2 M Global Theory Companion Theory Converse GL3 NF countable GL2  7d662d46f79b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/Gl3ConstantTermUnipotent.lean#L47-L49

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_eb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl3ConstantTermUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open GroundTheory.Automorphic.FourierWhittaker
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConverseGL3NF
variable {K : Type} [Field K] [NumberField K]
local notation "A" => algebraMap K 𝔸[K]
omit [NumberField K]

theorem P2M_GlobalTheory_CompanionTheory_ConverseGL3NF_countable_GL2__7d662d46f79b [Countable K] : Countable (GL (Fin 2) K) := by sorry

alias «GlobalTheory».«CompanionTheory».«ConverseGL3NF».«countable_GL2'» := P2M_GlobalTheory_CompanionTheory_ConverseGL3NF_countable_GL2__7d662d46f79b
