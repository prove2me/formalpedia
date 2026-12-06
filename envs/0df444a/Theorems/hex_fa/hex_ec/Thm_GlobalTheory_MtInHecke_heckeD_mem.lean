-- Prove2me | Theorems.hex_fa.hex_ec.Thm_GlobalTheory_MtInHecke_heckeD_mem
-- name    : GlobalTheory.MtInHecke.heckeD_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:42:22.219007+00:00
-- url     : https://prove2.me/theorems/faec78e7-cc34-5dd0-81e3-3b15b562008a
-- title:
--   Mt In Hecke: hecke D mem
-- statement:
--   The Mt In Hecke construction uses the hecke D mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeOperatorKeepsRationalIntegralLevelForms.lean#L89-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeOperatorKeepsRationalIntegralLevelForms.lean#L89-L101

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_4d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtLvlFormMemCutSp
import Definitions.hex_da.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TranslatedStdLatticeLatticeComparisonRational
import Definitions.hex_fa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameLevelSubgroupBoundedOpenHyperspecialStatement
import Definitions.hex_61.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRationalGLOfUnitaryGroupGramUnitGram
import Definitions.hex_f3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeExpNegOneOfLtOne
import Definitions.hex_61.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLevelFormsIffStdGroupTypeSpaceStatement
import Definitions.hex_9a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicFormFunctionValuesMemCoefficientLatticeStatement
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeOperatorKeepsRationalIntegralLevelForms
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_09.hex_7a.Thm_GlobalTheory_HeckeStdFacts_heckeD_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MtInHecke

theorem GlobalTheory.MtInHecke.heckeD_mem {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W]
    (Λ : Formalism.AUTREP.GAf L n → AddSubmonoid W) (J : Subgroup (Formalism.AUTREP.GAf L n)) (T : Set (Formalism.AUTREP.GAf L n))
    (hΛ : ∀ g, ∀ x ∈ T, Λ (g * x) ≤ Λ g) (f : Formalism.AUTREP.GAf L n → W) (hf : ∀ g, f g ∈ Λ g) (g : Formalism.AUTREP.GAf L n) :
    NG.heckeD J T f g ∈ Λ g := by sorry
