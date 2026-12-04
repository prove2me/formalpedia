-- Prove2me | Theorems.hex_e1.hex_af.Thm_Formalism_MainNotions_Gaps_LG_levGapD_gen
-- name    : Formalism.MainNotions.Gaps.LG.levGapD_gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:11:00.212588+00:00
-- url     : https://prove2.me/theorems/e1af4c94-4d84-5f53-8c5c-64968d273bde
-- title:
--   LG: lev Gap D gen
-- statement:
--   The LG construction uses the lev Gap D gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGap.lean#L314-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGap.lean#L314-L357

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ec.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapStab
import Definitions.hex_f0.hex_3e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapCls
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_26.hex_11.Def_Formalism_SharpRestriction_InertJacobiLevels_TrivialDatumMultiplicitySpaceSubsingleton
import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab
open scoped TensorProduct

theorem Formalism.MainNotions.Gaps.LG.levGapD_gen (D : D7) (pz : D.what₂.Word → 𝓞 D.host.E) (piG : Fin 2 → 𝓞 D.host.E)
    (hK : ∀ u, ((pz u : 𝓞 D.host.E) : D.host.E) ∈ D.host.K)
    (hpz : ∀ u, ((pz u : 𝓞 D.host.E) : D.host.E) * D.host.conj (pz u : D.host.E) = ((D.mem u).A.T : D.host.E))
    (hcong : ∀ u, (pz u - 1) ∈
      Ideal.span {((D.host.QS * D.host.q * D.host.d * (D.host.g 0 * D.host.g 1) ^ 2 : ℕ) : 𝓞 D.host.E)})
    (hpiK : ∀ i, ((piG i : 𝓞 D.host.E) : D.host.E) ∈ D.host.K)
    (hpiN : ∀ i, ((piG i : 𝓞 D.host.E) : D.host.E) * D.host.conj (piG i : D.host.E) = (D.host.g i : D.host.E))
    (ok : ∀ u, (parD D u (pz u) piG).AllOK (2 * D.R.f))
    (S : ∀ u, (parD D u (pz u) piG).Splits)
    (e : ∀ u, (D.mem u).C.cls 0 ≃ (parD D u (pz u) piG).Cls (S u))
    (hst : ∀ u c, Subsingleton ((D.mem u).C.stab 0 c))
    (hl : ∀ u c, (letI := D.host.cmStar; D.sp.crdLat0 (D.clsLat u 0 c)) =
      CS.globLat ((Quotient.out (e u c) : (parD D u (pz u) piG).GA) :
        GL (Fin D.R.k) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (parD D u (pz u) piG).Lb)
    (hTg : ∀ u i, Nat.Coprime (D.mem u).A.T (D.host.g i))
    (eT : ∀ u, (D.mem u).A.vT ≃ PlT D.host (D.mem u).A.T)
    (tau : ∀ u, D.what₂.places.Pl → ((D.mem u).A.vT ≃ D.what₂.Tau))
    (htau : ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w = (D.mem u).A.T → ∀ (v : (D.mem u).A.vT)
      (x : 𝓞 D.host.F), x ∈ (eT u v).1.asIdeal ↔
        (0 : WithTop ℤ) < D.what₂.places.val w (tauLL D (tau u w v) (algebraMap D.host.F D.host.E (x : D.host.F)))) :
    Nonempty (LevGapD D) := by sorry
