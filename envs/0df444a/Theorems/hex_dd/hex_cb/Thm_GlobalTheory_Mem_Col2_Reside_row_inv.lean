-- Prove2me | Theorems.hex_dd.hex_cb.Thm_GlobalTheory_Mem_Col2_Reside_row_inv
-- name    : GlobalTheory.Mem.Col2.Reside.row_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T11:18:17.55973+00:00
-- url     : https://prove2.me/theorems/ddcbbf0e-01a7-570f-ba63-141fe9de88df
-- title:
--   Reside: row inv
-- statement:
--   The Reside construction uses the row inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InclMulInvMul.lean#L237-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InclMulInvMul.lean#L237-L280

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_77.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FunKilled
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InclMulInvMul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f7.hex_31.Thm_Formalism_L2_Col_rll_incl_int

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST : Finset (Pl E)} {π : 𝓞 E} (v : HeightOneSpectrum (𝓞 F))
local notation "Rv" => E ⊗[F] v.adicCompletion F
local notation "ιv" => inclE (F := F) (E := E) (v.adicCompletion F)
local notation "𝒪v" => Formalism.BasicNotions.intV E v
local notation "pE" => algebraMap (𝓞 E) E π
variable (h : BasePi ST π)
include h
variable {M : Type} [AddCommGroup M] [Module (Formalism.BasicNotions.intV E v) M] (fT : baseDualV hc n ST v →ₗ[Formalism.BasicNotions.intV E v] M)
  (hL : ∀ x : baseDualV hc n ST v, x.1 ∈ latS (F := F) (v.adicCompletion F) (Formalism.BasicNotions.intV E v) (baseLb E n ST) → fT x = 0)
include hL

theorem GlobalTheory.Mem.Col2.Reside.row_inv {P : Pl E} (hcardP : (Nat.card (𝓞 E ⧸ P.asIdeal)).Prime) (huniq : ∀ Q ∈ ST, IsOver v Q → Q = P)
    (hne : fT ≠ 0) (hq : ∀ m : M, (⟨ιv (star pE), rll_incl_int v (cO E π)⟩ : 𝒪v) • m = 0) {g : GL (Fin n) Rv}
    (hU : g ∈ UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (v.adicCompletion F))
    (hS : g ∈ stabGL (latS (F := F) (v.adicCompletion F) 𝒪v (baseLb E n ST)))
    (hF : g ∈ stabFun (baseDualV hc n ST v) fT) : rowLocalCondition n π v g⁻¹ := by sorry
