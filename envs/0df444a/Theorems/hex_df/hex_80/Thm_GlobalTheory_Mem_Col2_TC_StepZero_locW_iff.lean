-- Prove2me | Theorems.hex_df.hex_80.Thm_GlobalTheory_Mem_Col2_TC_StepZero_locW_iff
-- name    : GlobalTheory.Mem.Col2.TC.StepZero.locW_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:45:01.284295+00:00
-- url     : https://prove2.me/theorems/df80bca1-e7e1-5665-8010-5630f2a28a37
-- title:
--   Step Zero: loc W iff
-- statement:
--   The Step Zero construction uses the loc W iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LvSameZero.lean#L292-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LvSameZero.lean#L292-L300

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.StepZero
open GlobalTheory.LvT.StartTie
attribute [local instance] starE

theorem GlobalTheory.Mem.Col2.TC.StepZero.locW_iff {LL : Type} [Field LL] [NumberField LL] (Pl : Rows.Places LL) (w : Pl.Pl) {V V' : Type} [AddCommGroup V] [Module LL V]
    [Module (𝓞 LL) V] [IsScalarTower (𝓞 LL) LL V] [AddCommGroup V'] [Module LL V'] [Module (𝓞 LL) V'] [IsScalarTower (𝓞 LL) LL V']
    (g : V ≃ₗ[LL] V') (M : Submodule (𝓞 LL) V) (M' : Submodule (𝓞 LL) V') (hg : ∀ x, g x ∈ M' ↔ x ∈ M) (x : V) :
    g x ∈ locW Pl w M' ↔ x ∈ locW Pl w M := by sorry
