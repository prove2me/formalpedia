-- Prove2me | Theorems.hex_f0.hex_9c.Thm_P2M_ChowFormHeightComparison__CF_P_mem_ker_coneHom_b271b14eff1c
-- name    : P2M_ChowFormHeightComparison__CF_P_mem_ker_coneHom_b271b14eff1c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:42:04.462075+00:00
-- url     : https://prove2.me/theorems/f09c967d-4e3b-538a-a0e8-0e13d9f72a60
-- title:
--   P2 M Chow Form Height Comparison  CF P mem ker cone Hom b271b14eff1c: P2 M Chow Form Height Comparison  CF P mem ker cone Hom b271b14eff1c
-- statement:
--   The P2 M Chow Form Height Comparison  CF P mem ker cone Hom b271b14eff1c construction uses the P2 M Chow Form Height Comparison  CF P mem ker cone Hom b271b14eff1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean#L136-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean#L136-L150

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.P
open ChowFormHeightComparison₂.CF.A
variable {R : Type} [CommRing R] {Z : Scheme.{0}} {B : LB Z} {m : ℕ} {p : Z ⟶ Sp R} {s : Fin m → B.Sec}
variable {k : Fin m} {t : Fin m → Γ(Z, nonzeroLocus (s k))}

theorem P2M_ChowFormHeightComparison__CF_P_mem_ker_coneHom_b271b14eff1c {z : Z} {i : B.ι} (hi : z ∈ B.U i) (g : MvPolynomial (Fin m) R) :
    g ∈ RingHom.ker (coneHom p s z i hi) ↔ ∀ d, ¬ IsUnit ((Z.presheaf.germ _ z hi).hom
      (eval₂Hom (algX p (B.U i)) (fun j => (s j).f i) (homogeneousComponent d g))) := by sorry

alias «ChowFormHeightComparison₂».«CF».«P».«mem_ker_coneHom» := P2M_ChowFormHeightComparison__CF_P_mem_ker_coneHom_b271b14eff1c
