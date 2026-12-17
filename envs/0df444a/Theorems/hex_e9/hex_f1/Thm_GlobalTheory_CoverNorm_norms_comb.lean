-- Prove2me | Theorems.hex_e9.hex_f1.Thm_GlobalTheory_CoverNorm_norms_comb
-- name    : GlobalTheory.CoverNorm.norms_comb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:20:35.70969+00:00
-- url     : https://prove2.me/theorems/e9f190bf-dc2e-5d66-9589-109c047cfc19
-- title:
--   Cover Norm: norms comb
-- statement:
--   The Cover Norm construction uses the norms comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormsComb.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormsComb.lean#L38-L54

import Mathlib
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_dc.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsTensorProductStatement
import Definitions.hex_c7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsDualBundleStatement
import Definitions.hex_ae.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsTensorPowerStatement
import Definitions.hex_64.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateWeightSmoothNormalizationStatement
import Definitions.hex_99.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsComb
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_4e.hex_c0.Thm_P2M_GlobalTheory_ShFam_Descent_Comparison__comb_d2b71234ad24

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.CoverNorm
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {V : Cover Y}

theorem GlobalTheory.CoverNorm.norms_comb {ι : Type} [Fintype ι] {L : ι → HermLB V.p} {f : ι → Y.X → Y.Fn} {a : ι → ∀ σ : F →+* ℂ, Pts Y σ → ℝ}
    {l : ι → ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ} (h : ∀ i, Norms V (L i) (f i) (a i) (l i)) (n : ι → ℤ) :
    Norms V (ArInt.comb L n) (fun x => ∏ i, f i x ^ n i) (fun σ y => ∑ i, (n i : ℝ) * a i σ y)
      (fun v e y => ∑ i, (n i : ℝ) * l i v e y) := by sorry
