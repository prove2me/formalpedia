-- Prove2me | Theorems.hex_e9.hex_ee.Thm_GlobalTheory_Mem_LastGrp_mem_JGsym_c
-- name    : GlobalTheory.Mem.LastGrp.mem_JGsym_c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:41:48.366078+00:00
-- url     : https://prove2.me/theorems/e9eef633-b96a-51b3-9414-9dfe59221037
-- title:
--   Last Grp: mem JGsym c
-- statement:
--   The Last Grp construction uses the mem JGsym c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricFlagBasisVectorEqSingleOfNoExtra.lean#L223-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricFlagBasisVectorEqSingleOfNoExtra.lean#L223-L231

import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_50.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFlagBasisVectorEqSingleOfNoExtra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LastGrp
open GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {n : ℕ}

theorem GlobalTheory.Mem.LastGrp.mem_JGsym_c (hd : ∀ a : E, IntAt P a → redP P a = 0 → IntAt P (a / (qOf P : E))) {k rS t c : ℕ} (hc : c = 0)
    (hn : rSym k rS ≤ n) (κ : GLint E n P)
    (h1 : ∀ x y : Fin n, lvSym k rS t y.1 < lvSym k rS t x.1 → redMat κ x y = 0)
    (h1' : ∀ x y : Fin n, lvSym k rS t y.1 < lvSym k rS t x.1 → redMat κ⁻¹ x y = 0)
    (h2 : ∀ x : Fin n, x.1 < rSym k rS → redMat κ x x = 1)
    (h3 : ∀ x y : Fin n, x.1 < k → y.1 = k + rS → redMat κ x y = 0) :
    GlobalTheory.CongLevel.extE c κ.1 ∈ LocE.JGsym P (qOf P) k rS (rSym k rS) t n c := by sorry
