-- Prove2me | Theorems.hex_dd.hex_06.Thm_P2M_ChowFormHeightComparison__CF_V_ker_aeval_eq_0b3a3c3ef130
-- name    : P2M_ChowFormHeightComparison__CF_V_ker_aeval_eq_0b3a3c3ef130
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T23:17:08.034399+00:00
-- url     : https://prove2.me/theorems/dd06c746-f49a-55a0-8801-9d77ed097db3
-- title:
--   P2 M Chow Form Height Comparison  CF V ker aeval eq 0b3a3c3ef130: P2 M Chow Form Height Comparison  CF V ker aeval eq 0b3a3c3ef130
-- statement:
--   The P2 M Chow Form Height Comparison  CF V ker aeval eq 0b3a3c3ef130 construction uses the P2 M Chow Form Height Comparison  CF V ker aeval eq 0b3a3c3ef130 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FinrankEqOfDimZero.lean#L22-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/FinrankEqOfDimZero.lean#L22-L74

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_3c.hex_cf.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_FinrankEqOfDimZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal IsRelevant relComps localMult chowDegree reduceMod divCycle)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.V
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω] {m : ℕ}

theorem P2M_ChowFormHeightComparison__CF_V_ker_aeval_eq_0b3a3c3ef130 (τ : Fin m → Ω) (k : Fin m) (hk : τ k = 1) :
    RingHom.ker (aeval τ : MvPolynomial (Fin m) κ →ₐ[κ] Ω) = GlobalTheory.CompHt.coneIdeal κ τ ⊔ Ideal.span {X k - 1} := by sorry

alias «ChowFormHeightComparison₂».«CF».«V».«ker_aeval_eq» := P2M_ChowFormHeightComparison__CF_V_ker_aeval_eq_0b3a3c3ef130
