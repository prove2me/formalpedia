-- Prove2me | Theorems.hex_f6.hex_a4.Thm_LocalConjugacy_Proof_LocalConjugacy_conjugate_le_of_finite_quotient_inclusions
-- name    : LocalConjugacy.Proof.LocalConjugacy.conjugate_le_of_finite_quotient_inclusions
-- status  : Proved
-- author  : @burkh4rt
-- created : 2026-09-30T15:51:03.432971+00:00
-- url     : https://prove2.me/theorems/f6a41f8f-cc73-4429-85ea-d0e7f581c414
-- title:
--   Conjugate inclusion detected in finite quotients
-- statement:
--   Let $G$ be a profinite group, let $H\le G$ be any subgroup, and let $K\le G$ be closed. For each open normal $U\trianglelefteq G$, write $\pi_U:G\to G/U$. Assume that for every $U$, some $q_U\in G/U$ satisfies $q_U\pi_U(H)q_U^{-1}\le\pi_U(K)$. Then
--
--   $$\exists g\in G,\qquad gHg^{-1}\le K.$$
--
--   This compactness principle recovers one conjugate inclusion from existence in every finite quotient. The subgroup $H$ need not be closed.
-- source:
--   Michael C. Burkhart, Local conjugacy in prosolvable groups, https://arxiv.org/abs/2609.37678; supporting formalization lemma, LocalConjugacy/FiniteQuotientConjugacy.lean, lines 72–107; source SHA-256 3da38790196a0816d87c4121caf78b023936182eabc6e1998473304af2d601bf.

import Definitions.hex_9a.hex_ed.Def_LocalConjugacy_Groups
import Definitions.hex_f8.hex_a3.Def_LocalConjugacy_Cohomology
import Definitions.hex_47.hex_bf.Def_LocalConjugacy_Examples
import Definitions.hex_64.hex_bc.Def_LocalConjugacy_Proof_Definitions
import Definitions.hex_49.hex_04.Def_LocalConjugacy_Proof_Bridges
import Definitions.hex_e2.hex_f6.Def_LocalConjugacy_Proof_Counterexamples_Heisenberg
import Definitions.hex_23.hex_a6.Def_LocalConjugacy_Proof_Counterexamples_HeisenbergStructure
import Definitions.hex_e1.hex_0d.Def_LocalConjugacy_Proof_Counterexamples_HeisenbergSupersolvable
import Definitions.hex_15.hex_fc.Def_LocalConjugacy_Proof_ConcreteGroups
import Definitions.hex_e5.hex_cc.Def_LocalConjugacy_Targets
import Definitions.hex_bd.hex_e8.Def_LocalConjugacy_Proof_Compactness
import Definitions.hex_9b.hex_c3.Def_LocalConjugacy_Proof_ProfiniteSylow
import Definitions.hex_00.hex_4d.Def_LocalConjugacy_Proof_StructuralImages
import Definitions.hex_dd.hex_91.Def_LocalConjugacy_Proof_FiniteAbelianCohomology
import Definitions.hex_d4.hex_ca.Def_LocalConjugacy_Proof_AbelianComplement
import Definitions.hex_49.hex_2f.Def_LocalConjugacy_Proof_QuotientReduction
import Definitions.hex_f4.hex_48.Def_LocalConjugacy_Proof_Cohomology
import Definitions.hex_16.hex_76.Def_LocalConjugacy_Proof_InvariantRestriction
import Definitions.hex_5c.hex_d7.Def_LocalConjugacy_Proof_CocycleActions
import Definitions.hex_2e.hex_5c.Def_LocalConjugacy_Proof_CoprimeCohomology
import Definitions.hex_ed.hex_3a.Def_LocalConjugacy_Proof_CocycleDescent
import Definitions.hex_e1.hex_34.Def_LocalConjugacy_Proof_CocycleZorn
import Definitions.hex_7e.hex_49.Def_LocalConjugacy_Proof_CocycleProducts
import Definitions.hex_da.hex_c9.Def_LocalConjugacy_Proof_FiniteCoefficientSubgroup
import Definitions.hex_70.hex_36.Def_LocalConjugacy_Proof_CocycleInvarianceSubgroup
import Definitions.hex_c7.hex_14.Def_LocalConjugacy_Proof_CocycleInjectivity
import Definitions.hex_61.hex_1e.Def_LocalConjugacy_Proof_CocycleRebase
import Definitions.hex_b3.hex_f6.Def_LocalConjugacy_Proof_FiniteHall
import Definitions.hex_b4.hex_0a.Def_LocalConjugacy_Proof_SupersolvableStructure
import Definitions.hex_a7.hex_c6.Def_LocalConjugacy_Proof_ProfiniteHall
import Definitions.hex_b5.hex_4c.Def_LocalConjugacy_Proof_ActionProductTopology
import Definitions.hex_8f.hex_ae.Def_LocalConjugacy_Proof_HallCohomology
import Definitions.hex_62.hex_33.Def_LocalConjugacy_Proof_SupersolvableRestriction
import Definitions.hex_ed.hex_93.Def_LocalConjugacy_Proof_NilpotentCoefficients
import Definitions.hex_29.hex_19.Def_LocalConjugacy_Proof_NonabelianComplement
import Definitions.hex_3a.hex_b4.Def_LocalConjugacy_Proof_ComplementSupersolvable
import Definitions.hex_1f.hex_dc.Def_LocalConjugacy_Proof_Counterexamples_Quaternion
import Definitions.hex_a8.hex_de.Def_LocalConjugacy_Proof_QuaternionCohomology
import Definitions.hex_0a.hex_a4.Def_LocalConjugacy_Proof_QuaternionMatrices
import Definitions.hex_e9.hex_b2.Def_LocalConjugacy_Proof_QuaternionAction
import Definitions.hex_6e.hex_e8.Def_LocalConjugacy_Proof_QuaternionComplements

universe u_1

theorem LocalConjugacy.Proof.LocalConjugacy.conjugate_le_of_finite_quotient_inclusions :
∀ {G : Type u_1} [inst : Group.{u_1} G] [inst_1 : TopologicalSpace.{u_1} G]
  [@LocalConjugacy.Proof.LocalConjugacy.Profinite.{u_1} G inst inst_1] (H K : @Subgroup.{u_1} G inst)
  (hK :
    @IsClosed.{u_1} G inst_1
      (@SetLike.coe.{u_1, u_1} (@Subgroup.{u_1} G inst) G (@Subgroup.instSetLike.{u_1} G inst) K))
  (hquot :
    ∀ (U : @OpenNormalSubgroup.{u_1} G inst inst_1),
      @Exists.{u_1 + 1}
        (@HasQuotient.Quotient.{u_1, u_1} G (@Subgroup.{u_1} G inst)
          (@QuotientGroup.instHasQuotientSubgroup.{u_1} G inst)
          (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1 (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U)))
        fun
          (q :
            @HasQuotient.Quotient.{u_1, u_1} G (@Subgroup.{u_1} G inst)
              (@QuotientGroup.instHasQuotientSubgroup.{u_1} G inst)
              (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1
                (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U))) =>
        @LE.le.{u_1}
          (@Subgroup.{u_1}
            (@HasQuotient.Quotient.{u_1, u_1} G (@Subgroup.{u_1} G inst)
              (@QuotientGroup.instHasQuotientSubgroup.{u_1} G inst)
              (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1 (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U)))
            (@QuotientGroup.Quotient.group.{u_1} G inst
              (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1 (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U))
              (@OpenNormalSubgroup.instNormal.{u_1} G inst inst_1 U)))
          (@Preorder.toLE.{u_1}
            (@Subgroup.{u_1}
              (@HasQuotient.Quotient.{u_1, u_1} G (@Subgroup.{u_1} G inst)
                (@QuotientGroup.instHasQuotientSubgroup.{u_1} G inst)
                (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1
                  (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U)))
              (@QuotientGroup.Quotient.group.{u_1} G inst
                (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1
                  (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U))
                (@OpenNormalSubgroup.instNormal.{u_1} G inst inst_1 U)))
            (@PartialOrder.toPreorder.{u_1}
              (@Subgroup.{u_1}
                (@HasQuotient.Quotient.{u_1, u_1} G (@Subgroup.{u_1} G inst)
                  (@QuotientGroup.instHasQuotientSubgroup.{u_1} G inst)
                  (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1
                    (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U)))
                (@QuotientGroup.Quotient.group.{u_1} G inst
                  (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1
                    (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U))
                  (@OpenNormalSubgroup.instNormal.{u_1} G inst inst_1 U)))
              (@Subgroup.instPartialOrder.{u_1}
                (@HasQuotient.Quotient.{u_1, u_1} G (@Subgroup.{u_1} G inst)
                  (@QuotientGroup.instHasQuotientSubgroup.{u_1} G inst)
                  (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1
                    (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U)))
                (@QuotientGroup.Quotient.group.{u_1} G inst
                  (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1
                    (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U))
                  (@OpenNormalSubgroup.instNormal.{u_1} G inst inst_1 U)))))
          (@LocalConjugacy.Proof.LocalConjugacy.conjugate.{u_1}
            (@HasQuotient.Quotient.{u_1, u_1} G (@Subgroup.{u_1} G inst)
              (@QuotientGroup.instHasQuotientSubgroup.{u_1} G inst)
              (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1 (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U)))
            (@QuotientGroup.Quotient.group.{u_1} G inst
              (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1 (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U))
              (@OpenNormalSubgroup.instNormal.{u_1} G inst inst_1 U))
            q
            (@Subgroup.map.{u_1, u_1} G inst
              (@HasQuotient.Quotient.{u_1, u_1} G (@Subgroup.{u_1} G inst)
                (@QuotientGroup.instHasQuotientSubgroup.{u_1} G inst)
                (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1
                  (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U)))
              (@QuotientGroup.Quotient.group.{u_1} G inst
                (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1
                  (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U))
                (@OpenNormalSubgroup.instNormal.{u_1} G inst inst_1 U))
              (@QuotientGroup.mk'.{u_1} G inst
                (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1
                  (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U))
                (@OpenNormalSubgroup.instNormal.{u_1} G inst inst_1 U))
              H))
          (@Subgroup.map.{u_1, u_1} G inst
            (@HasQuotient.Quotient.{u_1, u_1} G (@Subgroup.{u_1} G inst)
              (@QuotientGroup.instHasQuotientSubgroup.{u_1} G inst)
              (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1 (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U)))
            (@QuotientGroup.Quotient.group.{u_1} G inst
              (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1 (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U))
              (@OpenNormalSubgroup.instNormal.{u_1} G inst inst_1 U))
            (@QuotientGroup.mk'.{u_1} G inst
              (@OpenSubgroup.toSubgroup.{u_1} G inst inst_1 (@OpenNormalSubgroup.toOpenSubgroup.{u_1} G inst inst_1 U))
              (@OpenNormalSubgroup.instNormal.{u_1} G inst inst_1 U))
            K)),
  @Exists.{u_1 + 1} G fun (g : G) =>
    @LE.le.{u_1} (@Subgroup.{u_1} G inst)
      (@Preorder.toLE.{u_1} (@Subgroup.{u_1} G inst)
        (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} G inst) (@Subgroup.instPartialOrder.{u_1} G inst)))
      (@LocalConjugacy.Proof.LocalConjugacy.conjugate.{u_1} G inst g H) K := by sorry
