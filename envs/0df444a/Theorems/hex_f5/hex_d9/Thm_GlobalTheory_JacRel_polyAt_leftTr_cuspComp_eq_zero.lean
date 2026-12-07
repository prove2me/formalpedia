-- Prove2me | Theorems.hex_f5.hex_d9.Thm_GlobalTheory_JacRel_polyAt_leftTr_cuspComp_eq_zero
-- name    : GlobalTheory.JacRel.polyAt_leftTr_cuspComp_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:11:35.650368+00:00
-- url     : https://prove2.me/theorems/f5d94184-ef22-5dd7-b39a-91aae6df7f56
-- title:
--   Jac Rel: poly At left Tr cusp Comp eq zero
-- statement:
--   The Jac Rel construction uses the poly At left Tr cusp Comp eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LanglandsLemmaUnitaryLocal.lean#L159-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LanglandsLemmaUnitaryLocal.lean#L159-L299

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_27.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalComponentConstantTermStatement
import Definitions.hex_2d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalComponentConstantTerm
import Definitions.hex_c6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicSubScalarMul
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_a8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LanglandsLemmaUnitaryLocal
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.JacRel

theorem GlobalTheory.JacRel.polyAt_leftTr_cuspComp_eq_zero : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (r : ℕ) (Xf Yf : Matrix (Fin n) (Fin r) E), IsWittFrame σ J Xf Yf → GlobalTheory.Published.LanglandsLemmaUnitary →
    ∀ (v : HeightOneSpectrum (𝓞 F)) (t : E →ₐ[F] Fv F v) (B : GL (Fin n) (Fv F v)) (S : Finset (Fin r)),
    (∀ k ∈ S, ∀ i ≤ k, i ∈ S) → ∀ i ∈ S, ∀ (hi : i.val + 1 ≤ n),
    (∀ g ∈ GlobalTheory.SmGL.unipRad (Fv F v) (blockIndex hi), ∃ x : GLoc σ J v,
      IsCompAt σ J t B g x ∧ emb σ J v x ∈ GlobalTheory.StdPar.unip σ J Xf S) →
    ∀ (ϖ : (Fv F v)ˣ) (x₀ : GLoc σ J v) (e : (AF F ⊗[F] E)ˣ),
    IsCompAt σ J t B (GlobalTheory.SmGL.leviEmb (Fv F v) (blockIndex hi) (blockScalar₂ (Fv F v) n i ϖ)) x₀ →
    GlobalTheory.LeviBlockRealization.IsBlockCentre σ J Xf Yf i e (emb σ J v x₀) →
    ∀ (K : Subgroup (GAd σ J)), IsMaxCpt σ J K → ∀ (φ : GAd σ J → ℂ), IsAut σ J K φ →
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) (Fv F v)) V), IsSmooth π →
    ∀ (m : ℕ) (T : Fin m → V →ₗ[ℂ] (GAd σ J → ℂ)) (x : Fin m → V), (∀ j, IsIntertw σ J t B π (T j)) →
    φ = ∑ j, T j (x j) → ∀ (φc : GAd σ J → ℂ), GlobalTheory.StdPar.IsCuspComp σ J Xf Yf S K φ φc →
    ∀ (L : List ℂ), (∀ w, polyAt (jac (blockIndex hi) π (blockScalar₂ (Fv F v) n i ϖ)) L w = 0) →
      polyAt (GlobalTheory.LeviBlockRealization.leftTr σ J (emb σ J v x₀))
        (L.map fun c => c * ((deltaHalf (Fv F v) (fun j : Fin (i.val + 2) => Fin (blockSizes₂ n i j))
          (blockScalar₂ (Fv F v) n i ϖ) : ℂˣ) : ℂ)) φc = 0 := by sorry
