-- Prove2me | Theorems.hex_de.hex_e4.Thm_GlobalTheory_MtInType_mem_levPOf_H
-- name    : GlobalTheory.MtInType.mem_levPOf_H
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:33:41.897494+00:00
-- url     : https://prove2.me/theorems/dee4507e-dd94-5add-9d9c-d35973b027bc
-- title:
--   Mt In Type: mem lev POf H
-- statement:
--   The Mt In Type construction uses the mem lev POf H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteLevelFormsIffStdGroupTypeSpace.lean#L46-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DefiniteLevelFormsIffStdGroupTypeSpace.lean#L46-L49

import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_61.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRationalGLOfUnitaryGroupGramUnitGram
import Definitions.hex_fa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameLevelSubgroupBoundedOpenHyperspecialStatement
import Definitions.hex_31.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLevelFormsIffStdGroupTypeSpace
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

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
open GlobalTheory GlobalTheory.MtInType
variable {D : D7}
variable {V : HSp D} (hr : D.R.r ≤ V.rank) (Pg Q : Finset (Pl D.host.E)) (chi xi : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ)
variable {G₀ : Type} [Group G₀]

theorem GlobalTheory.MtInType.mem_levPOf_H {K : Type} [Field K] (eG : G₀ ≃* G0 Pg D.R.r) (σ : K →+* ℂ) (P₀ : Subgroup G₀) (ψ₀ : P₀ →* Kˣ) (x : G₀) :
    eG x ∈ (levPOf eG σ P₀ ψ₀).H ↔ x ∈ P₀ := by sorry
