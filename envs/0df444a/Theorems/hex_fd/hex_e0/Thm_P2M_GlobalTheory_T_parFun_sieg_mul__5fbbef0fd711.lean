-- Prove2me | Theorems.hex_fd.hex_e0.Thm_P2M_GlobalTheory_T_parFun_sieg_mul__5fbbef0fd711
-- name    : P2M_GlobalTheory_T_parFun_sieg_mul__5fbbef0fd711
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T21:58:27.001987+00:00
-- url     : https://prove2.me/theorems/fde0f9af-3fc0-443d-98a6-ce98249b4e92
-- title:
--   P2 M Global Theory T par Fun sieg mul  5fbbef0fd711: P2 M Global Theory T par Fun sieg mul  5fbbef0fd711
-- statement:
--   The P2 M Global Theory T par Fun sieg mul  5fbbef0fd711 construction uses the P2 M Global Theory T par Fun sieg mul  5fbbef0fd711 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParFunSiegMulStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParFunSiegMulStatement.lean#L9-L10

import Mathlib
import Definitions.hex_84.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParFunSiegMul
import Definitions.hex_34.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnipVal
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_31.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParFunSiegMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.KSp GlobalTheory.SplitUnitary
open GlobalTheory.WeilM (UG IsQuad IsHerm ResEtaPow)
open GlobalTheory.SplitWeil (SB nabs)
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_parFun_sieg_mul__5fbbef0fd711 : ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (E : Type) [Field E] [Algebra F E] [TopologicalSpace E] [IsModuleTopology F E] (c : E →ₐ[F] E) (δ : E) (hE : IsQuad c δ) (α : Type) [Fintype α] [DecidableEq α] (ν : Type) [Fintype ν] [DecidableEq ν] (Q : Matrix α α E) (_ : IsHerm c Q) (ψ : AddChar F ℂ) (hψ : Continuous ψ) (_ : ∀ t, ‖ψ t‖ = 1) (_ : ψ ≠ 1) (χ : Eˣ →* Circle) (_ : Continuous χ) (_ : ResEtaPow (R := F) ⊥ χ (Fintype.card α)), (∀ φ : Matrix α ν E → ℂ, parFun c ψ χ Q (mat c (1 : UG c (stdJ ν E))) φ = φ) ∧ ∀ p ∈ sieg c ν, ∀ q ∈ sieg c ν, ∀ φ : Matrix α ν E → ℂ, parFun c ψ χ Q (mat c (p * q)) φ = parFun c ψ χ Q (mat c p) (parFun c ψ χ Q (mat c q) φ) := by sorry

alias «GlobalTheory».«T».«parFun_sieg_mul'» := P2M_GlobalTheory_T_parFun_sieg_mul__5fbbef0fd711
