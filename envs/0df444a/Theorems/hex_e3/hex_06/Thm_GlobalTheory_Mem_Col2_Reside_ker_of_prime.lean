-- Prove2me | Theorems.hex_e3.hex_06.Thm_GlobalTheory_Mem_Col2_Reside_ker_of_prime
-- name    : GlobalTheory.Mem.Col2.Reside.ker_of_prime
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T11:17:01.157309+00:00
-- url     : https://prove2.me/theorems/e3061a68-f875-54c6-a0a2-8852b1591e90
-- title:
--   Reside: ker of prime
-- statement:
--   The Reside construction uses the ker of prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InclMulInvMul.lean#L36-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InclMulInvMul.lean#L36-L52

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.Reside

theorem GlobalTheory.Mem.Col2.Reside.ker_of_prime {A M N : Type} [AddCommGroup A] [AddCommGroup M] [AddCommGroup N] (f : A →+ M) (ψ : A →+ N)
    (hN : (Nat.card N).Prime) (hf : ∃ a, f a ≠ 0) (hle : ∀ x, ψ x = 0 → f x = 0) (x : A) (hx : f x = 0) : ψ x = 0 := by sorry
