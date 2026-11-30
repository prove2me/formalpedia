-- Prove2me | Theorems.hex_f8.hex_1c.Thm_LocalConjugacy_Proof_LocalConjugacy_conjugate_of_closed_approximations
-- name    : LocalConjugacy.Proof.LocalConjugacy.conjugate_of_closed_approximations
-- status  : Proved
-- author  : @burkh4rt
-- created : 2026-09-30T15:53:20.34938+00:00
-- url     : https://prove2.me/theorems/f81c675c-6b6c-4b6c-af94-e8cfcd4dab9c
-- title:
--   Conjugacy from directed closed approximations
-- statement:
--   Let $G$ be a topological group with compact underlying space, and let $H,K\le G$. Let $(H_i)_{i\in I}$ and $(K_i)_{i\in I}$ be families of closed subgroups indexed by a nonempty set $I$. Suppose that $\bigcap_iH_i\subseteq H$ and $\bigcap_iK_i\subseteq K$. Assume the families are jointly downward directed: for every $i,j$ there is $k$ with $H_k\le H_i\cap H_j$ and $K_k\le K_i\cap K_j$. Finally, suppose that for every $i$ there is $g_i\in G$ such that $g_iHg_i^{-1}\le K_i$ and $g_i^{-1}Kg_i\le H_i$. Then
--
--   $$\exists g\in G,\qquad gHg^{-1}=K.$$
--
--   This compactness lemma assembles compatible approximate conjugacy conditions into an exact conjugacy.
-- source:
--   Michael C. Burkhart, Local conjugacy in prosolvable groups, https://arxiv.org/abs/2609.37678; supporting formalization lemma, LocalConjugacy/Compactness.lean, lines 25–63; source SHA-256 eef0c6ac937d8ae7cd7630c5bb1c65e493dfe169f8a6544ede12021be54df19e.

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

universe u_1 u_2

theorem LocalConjugacy.Proof.LocalConjugacy.conjugate_of_closed_approximations :
∀ {G : Type u_1} [inst : Group.{u_1} G] [inst_1 : TopologicalSpace.{u_1} G] [@IsTopologicalGroup.{u_1} G inst_1 inst]
  [@CompactSpace.{u_1} G inst_1] {ι : Type u_2} [Nonempty.{u_2 + 1} ι] (H K : @Subgroup.{u_1} G inst)
  (Hs Ks : ι → @Subgroup.{u_1} G inst)
  (hHclosed :
    ∀ (i : ι),
      @IsClosed.{u_1} G inst_1
        (@SetLike.coe.{u_1, u_1} (@Subgroup.{u_1} G inst) G (@Subgroup.instSetLike.{u_1} G inst) (Hs i)))
  (hKclosed :
    ∀ (i : ι),
      @IsClosed.{u_1} G inst_1
        (@SetLike.coe.{u_1, u_1} (@Subgroup.{u_1} G inst) G (@Subgroup.instSetLike.{u_1} G inst) (Ks i)))
  (hHsep :
    ∀ (x : G),
      (∀ (i : ι),
          @Membership.mem.{u_1, u_1} G (@Subgroup.{u_1} G inst)
            (@SetLike.instMembership.{u_1, u_1} (@Subgroup.{u_1} G inst) G (@Subgroup.instSetLike.{u_1} G inst)) (Hs i)
            x) →
        @Membership.mem.{u_1, u_1} G (@Subgroup.{u_1} G inst)
          (@SetLike.instMembership.{u_1, u_1} (@Subgroup.{u_1} G inst) G (@Subgroup.instSetLike.{u_1} G inst)) H x)
  (hKsep :
    ∀ (x : G),
      (∀ (i : ι),
          @Membership.mem.{u_1, u_1} G (@Subgroup.{u_1} G inst)
            (@SetLike.instMembership.{u_1, u_1} (@Subgroup.{u_1} G inst) G (@Subgroup.instSetLike.{u_1} G inst)) (Ks i)
            x) →
        @Membership.mem.{u_1, u_1} G (@Subgroup.{u_1} G inst)
          (@SetLike.instMembership.{u_1, u_1} (@Subgroup.{u_1} G inst) G (@Subgroup.instSetLike.{u_1} G inst)) K x)
  (hdir :
    ∀ (i j : ι),
      @Exists.{u_2 + 1} ι fun (k : ι) =>
        And
          (@LE.le.{u_1} (@Subgroup.{u_1} G inst)
            (@Preorder.toLE.{u_1} (@Subgroup.{u_1} G inst)
              (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} G inst) (@Subgroup.instPartialOrder.{u_1} G inst)))
            (Hs k) (Hs i))
          (And
            (@LE.le.{u_1} (@Subgroup.{u_1} G inst)
              (@Preorder.toLE.{u_1} (@Subgroup.{u_1} G inst)
                (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} G inst) (@Subgroup.instPartialOrder.{u_1} G inst)))
              (Hs k) (Hs j))
            (And
              (@LE.le.{u_1} (@Subgroup.{u_1} G inst)
                (@Preorder.toLE.{u_1} (@Subgroup.{u_1} G inst)
                  (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} G inst) (@Subgroup.instPartialOrder.{u_1} G inst)))
                (Ks k) (Ks i))
              (@LE.le.{u_1} (@Subgroup.{u_1} G inst)
                (@Preorder.toLE.{u_1} (@Subgroup.{u_1} G inst)
                  (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} G inst) (@Subgroup.instPartialOrder.{u_1} G inst)))
                (Ks k) (Ks j)))))
  (hloc :
    ∀ (i : ι),
      @Exists.{u_1 + 1} G fun (g : G) =>
        And
          (@Membership.mem.{u_1, u_1} G (Set.{u_1} G) (@Set.instMembership.{u_1} G)
            (@LocalConjugacy.Proof.LocalConjugacy.transporter.{u_1} G inst H (Ks i)) g)
          (@Membership.mem.{u_1, u_1} G (Set.{u_1} G) (@Set.instMembership.{u_1} G)
            (@LocalConjugacy.Proof.LocalConjugacy.transporter.{u_1} G inst K (Hs i))
            (@Inv.inv.{u_1} G
              (@InvOneClass.toInv.{u_1} G
                (@DivInvOneMonoid.toInvOneClass.{u_1} G
                  (@DivisionMonoid.toDivInvOneMonoid.{u_1} G (@Group.toDivisionMonoid.{u_1} G inst))))
              g))),
  @LocalConjugacy.Proof.LocalConjugacy.Conjugate.{u_1} G inst H K := by sorry
