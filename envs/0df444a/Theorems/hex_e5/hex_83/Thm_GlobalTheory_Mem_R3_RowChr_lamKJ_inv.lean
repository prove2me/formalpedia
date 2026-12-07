-- Prove2me | Theorems.hex_e5.hex_83.Thm_GlobalTheory_Mem_R3_RowChr_lamKJ_inv
-- name    : GlobalTheory.Mem.R3.RowChr.lamKJ_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:07:00.371599+00:00
-- url     : https://prove2.me/theorems/e583ec33-7e95-5d14-b1cf-dafb95c0ef03
-- title:
--   Row Chr: lam KJ inv
-- statement:
--   The Row Chr construction uses the lam KJ inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowLevelCharacterTranslationEqFlagCharacter.lean#L69-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowLevelCharacterTranslationEqFlagCharacter.lean#L69-L87

import Mathlib
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryFiniteAdelicPointAsMatrixMemFlagIwahori
import Definitions.hex_df.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTupleUnitaryFormsEquivPeriodRowForms
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_01.hex_fe.Def_Formalism_LocalToGlobal_Columns_DetChrOf
import Definitions.hex_4d.hex_11.Def_Formalism_LocalToGlobal_NumberFieldFamilies_IdTransSM
import Definitions.hex_eb.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowLevelCharacterTranslationEqFlagCharacter
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowChr
variable {κ K : Type} [CommRing κ] [Field K]

theorem GlobalTheory.Mem.R3.RowChr.lamKJ_inv {a n r t m : ℕ} (e : a = n) (hn : n = r + m * t) (hr : r ≤ n) (χ : ℕ → κˣ →* Kˣ)
    (R : GL (Fin a) κ) (g : GL (Fin r) κ) (u : GL (Fin n) κ)
    (hu : u = (Units.map (Matrix.reindexAlgEquiv κ κ (finCongr e)).toMonoidHom R)⁻¹ * Formalism.L2.Col.diagEmb κ hr g)
    (hm : u ∈ Formalism.L2.Col.HKJ κ n r t m) :
    (Formalism.L2.Col.lamKJ χ n r t m)⁻¹ ⟨u, hm⟩ = ∏ s ∈ Finset.range m, χ s (dBlk (blkOf r t) (s + 1) R) := by sorry
