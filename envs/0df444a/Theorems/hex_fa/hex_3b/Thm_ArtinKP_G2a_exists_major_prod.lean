-- Prove2me | Theorems.hex_fa.hex_3b.Thm_ArtinKP_G2a_exists_major_prod
-- name    : ArtinKP.G2a.exists_major_prod
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-17T10:06:31.890438+00:00
-- url     : https://prove2.me/theorems/fa3b8a99-c6b8-4649-87a1-5ac2e794bdd3
-- title:
--   ArtinKP.G2a.exists_major_prod: intermediate lemma of the Kazhdan–Patterson leaf of Artin's primitive root conjecture (a twisted Voronoi identity for the cubic theta function)
-- statement:
--   An intermediate lemma of the split of the formal proof of `ArtinPrimitiveRoots.exists_cutoff_exists_tsum_thetaWhittaker_sub_tsum_weylWhittaker_rotInvariant`, carved for this platform from the Lean development *the Kazhdan–Patterson leaf of Artin's primitive root conjecture (a twisted Voronoi identity for the cubic theta function)* by the submitter, written with Claude. The statement and its proof are that development's. It formalizes part of the proof of Theorem 1.2 of OpenAI's paper *Primitive roots for every admissible integer base* (2026; github.com/openai/math, family 029), the step that rests on the cubic theta function of D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `ArtinKP.G2a`, with `open scoped MatrixGroups ComplexConjugate ENNReal Topology Classical`, `open MeasureTheory Set NumberField Filter IsDedekindDomain ArtinPrimitiveRoots Metric`, `open ArtinKP.A ArtinKP.S ArtinKP.B ArtinKP.RF ArtinKP.X ArtinKP.B1 ArtinKP.C5 ArtinKP.N ArtinKP.K`):
--
--   ```lean
--   theorem exists_major_prod (hE : ThmE hG hz6 g P) (Φ : GSection ι P 𝔪) (p : ℕ) (K : ℝ) :
--       ∃ u : {ν : SInt 𝔪 // ν ≠ 0} → ℝ, Summable u ∧
--         ∀ (ν : {ν : SInt 𝔪 // ν ≠ 0}) (b : InfinitePlace F → ℝ), (∀ w, 0 ≤ b w) →
--           (∀ w : InfinitePlace F, (w ((ν : SInt 𝔪) : F)) ^ (2 / 3 : ℝ) *
--             (1 + w ((ν : SInt 𝔪) : F)) ^ p * b w ≤ K * ((1 + w ((ν : SInt 𝔪) : F)) ^ 4)⁻¹) →
--           (∏ w : InfinitePlace F, (1 + w ((ν : SInt 𝔪) : F)) ^ p) *
--             (‖T.tau hG hz6 Φ (ν : SInt 𝔪)‖ * ∏ w, b w) ≤ u ν
--   ```
--
--   **Definitions.** The statement is written with `ArtinKP.A.CubicPkg` and `ArtinKP.A.Good` (definitions bundle `ArtinKPB000` of this split); `ArtinKP.S.GSection` (definitions bundle `ArtinKPB002` of this split); `ArtinKP.T.tau` (definitions bundle `ArtinKPB015` of this split); `ArtinKP.G2a.ThmE` (definitions bundle `ArtinKPB017` of this split).
--
--   **Used by.** The proof of `ArtinKP.GR.weylFlip_of_thmE` of this split imports it.
-- source:
--   the submitter, written with Claude, the Kazhdan–Patterson leaf of Artin's primitive root conjecture (a twisted Voronoi identity for the cubic theta function); after part of the proof of Theorem 1.2 of OpenAI's paper *Primitive roots for every admissible integer base* (2026; github.com/openai/math, family 029), the step that rests on the cubic theta function of D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142

import Mathlib
import Definitions.hex_31.hex_bc.Def_ArtinHecke
import Definitions.hex_22.hex_64.Def_ArtinHeckeLocalCoeff
import Definitions.hex_36.hex_b3.Def_ArtinHeckePoissonLocal
import Definitions.hex_a4.hex_97.Def_ArtinHeckeProbe
import Definitions.hex_0a.hex_76.Def_ArtinHeckeSModel
import Definitions.hex_2e.hex_d3.Def_ArtinHeckeTheta
import Definitions.hex_15.hex_29.Def_DedekindDomain_Completion_BaseChange
import Definitions.hex_24.hex_a2.Def_ExtCitation_LocalLevelResidues
import Definitions.hex_ad.hex_ac.Def_IsDedekindDomain_FiniteUnitIdeles
import Definitions.hex_12.hex_c8.Def_IsDedekindDomain_FiniteUnitIdelesOutside
import Definitions.hex_12.hex_00.Def_LanglandsTunnell_ArtinCoreCTM
import Definitions.hex_5a.hex_93.Def_M4aHerbrand_GenuineDescent
import Definitions.hex_4c.hex_79.Def_M4aHerbrand_IdeleClassVocab
import Definitions.hex_2a.hex_4f.Def_M4aHerbrand_SIdeleClassGroup
import Definitions.hex_9f.hex_b3.Def_NormIndex_AdmissibleExpOfDegree
import Definitions.hex_69.hex_ff.Def_NumberField_ArchimedeanIdeleModule
import Definitions.hex_8d.hex_3f.Def_NumberField_PlaceDecompositionAction
import Definitions.hex_c8.hex_4b.Def_NumberField_TateGlobalZeta
import Definitions.hex_fc.hex_0d.Def_ArtinKPB017

section

attribute [-instance] _root_.ArtinKP.N2.levelGroup_finiteIndex

open scoped MatrixGroups ComplexConjugate ENNReal Topology Classical
open MeasureTheory Set NumberField Filter IsDedekindDomain ArtinPrimitiveRoots Metric

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArtinKP.G2a

open ArtinKP.A ArtinKP.S ArtinKP.B ArtinKP.RF ArtinKP.X ArtinKP.B1 ArtinKP.C5 ArtinKP.N ArtinKP.K

noncomputable section

variable {F : Type*} [Field F] [NumberField F] [IsTotallyComplex F] {𝔪 : Ideal (𝓞 F)}
variable {ι : F →+* ℂ} {P : CubicPkg F}
variable (hG : Good 𝔪) {z6 : 𝓞 F} (hz6 : IsPrimitiveRoot z6 6)

variable {hG hz6} {g : AllowedGen ι 𝔪}

theorem exists_major_prod (hE : ThmE hG hz6 g P) (Φ : GSection ι P 𝔪) (p : ℕ) (K : ℝ) :
    ∃ u : {ν : SInt 𝔪 // ν ≠ 0} → ℝ, Summable u ∧
      ∀ (ν : {ν : SInt 𝔪 // ν ≠ 0}) (b : InfinitePlace F → ℝ), (∀ w, 0 ≤ b w) →
        (∀ w : InfinitePlace F, (w ((ν : SInt 𝔪) : F)) ^ (2 / 3 : ℝ) *
          (1 + w ((ν : SInt 𝔪) : F)) ^ p * b w ≤ K * ((1 + w ((ν : SInt 𝔪) : F)) ^ 4)⁻¹) →
        (∏ w : InfinitePlace F, (1 + w ((ν : SInt 𝔪) : F)) ^ p) *
          (‖T.tau hG hz6 Φ (ν : SInt 𝔪)‖ * ∏ w, b w) ≤ u ν := by
  sorry

end

end ArtinKP.G2a
end
