-- Prove2me | Theorems.hex_f0.hex_27.Thm_GlobalTheory_HTLine_exists_tanBasis
-- name    : GlobalTheory.HTLine.exists_tanBasis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:01:32.585486+00:00
-- url     : https://prove2.me/theorems/f027bfa1-184c-56d4-905c-3b25b7443ff8
-- title:
--   HTLine: exists tan Basis
-- statement:
--   The HTLine construction uses the exists tan Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAffineDomainFrameHasDR.lean#L93-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAffineDomainFrameHasDR.lean#L93-L101

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_f8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsTanBasisOfUniqueCombinationStatement
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_79.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsTrans
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineDomainFrameHasDR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.HTLine
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.HTLine.exists_tanBasis (Z : Mdl Y i₀) {U₀ U : Z.X.Opens} (hU₀ : IsAffineOpen U₀) (hU : IsAffineOpen U)
    (ρ : Γ(Z.X, U₀) →+* Γ(Z.X, U)) (eρ : spMap ρ ≫ hU₀.fromSpec = hU.fromSpec) {w₀ : Vecs Dw (Y Z.i).t Γ(Z.X, U₀)}
    (hfr : IntFrame Z hU₀ w₀) : ∃ (g : ℕ) (e : Fin g → (Sp (DualNumber Γ(Z.X, U)) ⟶ (Y Z.i).t.G.left)),
      GlobalTheory.LineNorm.IsTanBasis (Y Z.i).t (R := Γ(Z.X, U)) (hU.fromSpec ≫ Z.π) e := by sorry
