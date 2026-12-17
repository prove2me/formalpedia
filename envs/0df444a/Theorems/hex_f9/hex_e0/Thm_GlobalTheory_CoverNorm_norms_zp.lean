-- Prove2me | Theorems.hex_f9.hex_e0.Thm_GlobalTheory_CoverNorm_norms_zp
-- name    : GlobalTheory.CoverNorm.norms_zp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:26:59.67595+00:00
-- url     : https://prove2.me/theorems/f9e037b1-30af-5f97-a69a-f83f4fe2c4f2
-- title:
--   Cover Norm: norms zp
-- statement:
--   The Cover Norm construction uses the norms zp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormsComb.lean#L19-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormsComb.lean#L19-L36

import Mathlib
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_dc.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsTensorProductStatement
import Definitions.hex_c7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsDualBundleStatement
import Definitions.hex_ae.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsTensorPowerStatement
import Definitions.hex_64.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateWeightSmoothNormalizationStatement
import Definitions.hex_99.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsComb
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

theorem GlobalTheory.CoverNorm.norms_zp {L : HermLB V.p} {f : Y.X → Y.Fn} {a : ∀ σ : F →+* ℂ, Pts Y σ → ℝ}
    {l : ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ} (h : Norms V L f a l) (m : ℤ) :
    Norms V (ArInt.zp L m) (fun x => f x ^ m) (fun σ y => m * a σ y) (fun v e y => m * l v e y) := by sorry
