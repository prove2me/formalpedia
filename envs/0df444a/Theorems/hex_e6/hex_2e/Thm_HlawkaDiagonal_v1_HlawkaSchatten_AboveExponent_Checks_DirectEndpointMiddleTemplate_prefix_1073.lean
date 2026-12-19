-- Prove2me | Theorems.hex_e6.hex_2e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectEndpointMiddleTemplate_prefix_1073
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate.prefix_1073
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T12:11:08.753674+00:00
-- url     : https://prove2.me/theorems/e62ebf1e-7f13-5f79-9497-c307f112cb8e
-- title:
--   prefix_1073
-- statement:
--   The unchanged pinned theorem HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate.prefix_1073. Unexported helpers remain inside this solution.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/DirectEndpointMiddleEvaluationBlock16.lean; Git blob a1470ca2475866517bab49278849e2c336ce533d; source SHA-256 ce2d231a9b6322b7e15c466677e6c6a8dddb2ae6bc5278c92568b1eb2ba0e519; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact original declarations with audited helpers private; mechanical namespace/import/public-data qualification only.

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_13.hex_d3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectCoefficientTemplateV2
import Definitions.hex_e7.hex_f4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_DirectEndpointMiddleTemplate
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact
import Theorems.hex_ea.hex_cb.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_DirectEndpointMiddleTemplate_prefix_993
import Theorems.hex_af.hex_90.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_SourceTemplate_source_evalGraph_append

set_option autoImplicit false
open scoped BigOperators Topology ContDiff
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
open HlawkaSchatten.BelowExponent.Vertex
open HlawkaSchatten.AboveExponent.Checks
open RationalInterval ArithmeticGraph SourceTemplate
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate.prefix_1073 (B : Fin 1080 → RatBounds) (thetaQ Dq : ℚ) (p tau mu : ℝ) :
    evalGraph [p,tau,mu] ((skeleton B thetaQ Dq).take 1073) = some (DirectCoefficientTemplate.values (prefixBounds B) thetaQ p tau mu ++ [(v754 B thetaQ Dq p tau mu), (v755 B thetaQ Dq p tau mu), (v756 B thetaQ Dq p tau mu), (v757 B thetaQ Dq p tau mu), (v758 B thetaQ Dq p tau mu), (v759 B thetaQ Dq p tau mu), (v760 B thetaQ Dq p tau mu), (v761 B thetaQ Dq p tau mu), (v762 B thetaQ Dq p tau mu), (v763 B thetaQ Dq p tau mu), (v764 B thetaQ Dq p tau mu), (v765 B thetaQ Dq p tau mu), (v766 B thetaQ Dq p tau mu), (v767 B thetaQ Dq p tau mu), (v768 B thetaQ Dq p tau mu), (v769 B thetaQ Dq p tau mu), (v770 B thetaQ Dq p tau mu), (v771 B thetaQ Dq p tau mu), (v772 B thetaQ Dq p tau mu), (v773 B thetaQ Dq p tau mu), (v774 B thetaQ Dq p tau mu), (v775 B thetaQ Dq p tau mu), (v776 B thetaQ Dq p tau mu), (v777 B thetaQ Dq p tau mu), (v778 B thetaQ Dq p tau mu), (v779 B thetaQ Dq p tau mu), (v780 B thetaQ Dq p tau mu), (v781 B thetaQ Dq p tau mu), (v782 B thetaQ Dq p tau mu), (v783 B thetaQ Dq p tau mu), (v784 B thetaQ Dq p tau mu), (v785 B thetaQ Dq p tau mu), (v786 B thetaQ Dq p tau mu), (v787 B thetaQ Dq p tau mu), (v788 B thetaQ Dq p tau mu), (v789 B thetaQ Dq p tau mu), (v790 B thetaQ Dq p tau mu), (v791 B thetaQ Dq p tau mu), (v792 B thetaQ Dq p tau mu), (v793 B thetaQ Dq p tau mu), (v794 B thetaQ Dq p tau mu), (v795 B thetaQ Dq p tau mu), (v796 B thetaQ Dq p tau mu), (v797 B thetaQ Dq p tau mu), (v798 B thetaQ Dq p tau mu), (v799 B thetaQ Dq p tau mu), (v800 B thetaQ Dq p tau mu), (v801 B thetaQ Dq p tau mu), (v802 B thetaQ Dq p tau mu), (v803 B thetaQ Dq p tau mu), (v804 B thetaQ Dq p tau mu), (v805 B thetaQ Dq p tau mu), (v806 B thetaQ Dq p tau mu), (v807 B thetaQ Dq p tau mu), (v808 B thetaQ Dq p tau mu), (v809 B thetaQ Dq p tau mu), (v810 B thetaQ Dq p tau mu), (v811 B thetaQ Dq p tau mu), (v812 B thetaQ Dq p tau mu), (v813 B thetaQ Dq p tau mu), (v814 B thetaQ Dq p tau mu), (v815 B thetaQ Dq p tau mu), (v816 B thetaQ Dq p tau mu), (v817 B thetaQ Dq p tau mu), (v818 B thetaQ Dq p tau mu), (v819 B thetaQ Dq p tau mu), (v820 B thetaQ Dq p tau mu), (v821 B thetaQ Dq p tau mu), (v822 B thetaQ Dq p tau mu), (v823 B thetaQ Dq p tau mu), (v824 B thetaQ Dq p tau mu), (v825 B thetaQ Dq p tau mu), (v826 B thetaQ Dq p tau mu), (v827 B thetaQ Dq p tau mu), (v828 B thetaQ Dq p tau mu), (v829 B thetaQ Dq p tau mu), (v830 B thetaQ Dq p tau mu), (v831 B thetaQ Dq p tau mu), (v832 B thetaQ Dq p tau mu), (v833 B thetaQ Dq p tau mu), (v834 B thetaQ Dq p tau mu), (v835 B thetaQ Dq p tau mu), (v836 B thetaQ Dq p tau mu), (v837 B thetaQ Dq p tau mu), (v838 B thetaQ Dq p tau mu), (v839 B thetaQ Dq p tau mu), (v840 B thetaQ Dq p tau mu), (v841 B thetaQ Dq p tau mu), (v842 B thetaQ Dq p tau mu), (v843 B thetaQ Dq p tau mu), (v844 B thetaQ Dq p tau mu), (v845 B thetaQ Dq p tau mu), (v846 B thetaQ Dq p tau mu), (v847 B thetaQ Dq p tau mu), (v848 B thetaQ Dq p tau mu), (v849 B thetaQ Dq p tau mu), (v850 B thetaQ Dq p tau mu), (v851 B thetaQ Dq p tau mu), (v852 B thetaQ Dq p tau mu), (v853 B thetaQ Dq p tau mu), (v854 B thetaQ Dq p tau mu), (v855 B thetaQ Dq p tau mu), (v856 B thetaQ Dq p tau mu), (v857 B thetaQ Dq p tau mu), (v858 B thetaQ Dq p tau mu), (v859 B thetaQ Dq p tau mu), (v860 B thetaQ Dq p tau mu), (v861 B thetaQ Dq p tau mu), (v862 B thetaQ Dq p tau mu), (v863 B thetaQ Dq p tau mu), (v864 B thetaQ Dq p tau mu), (v865 B thetaQ Dq p tau mu), (v866 B thetaQ Dq p tau mu), (v867 B thetaQ Dq p tau mu), (v868 B thetaQ Dq p tau mu), (v869 B thetaQ Dq p tau mu), (v870 B thetaQ Dq p tau mu), (v871 B thetaQ Dq p tau mu), (v872 B thetaQ Dq p tau mu), (v873 B thetaQ Dq p tau mu), (v874 B thetaQ Dq p tau mu), (v875 B thetaQ Dq p tau mu), (v876 B thetaQ Dq p tau mu), (v877 B thetaQ Dq p tau mu), (v878 B thetaQ Dq p tau mu), (v879 B thetaQ Dq p tau mu), (v880 B thetaQ Dq p tau mu), (v881 B thetaQ Dq p tau mu), (v882 B thetaQ Dq p tau mu), (v883 B thetaQ Dq p tau mu), (v884 B thetaQ Dq p tau mu), (v885 B thetaQ Dq p tau mu), (v886 B thetaQ Dq p tau mu), (v887 B thetaQ Dq p tau mu), (v888 B thetaQ Dq p tau mu), (v889 B thetaQ Dq p tau mu), (v890 B thetaQ Dq p tau mu), (v891 B thetaQ Dq p tau mu), (v892 B thetaQ Dq p tau mu), (v893 B thetaQ Dq p tau mu), (v894 B thetaQ Dq p tau mu), (v895 B thetaQ Dq p tau mu), (v896 B thetaQ Dq p tau mu), (v897 B thetaQ Dq p tau mu), (v898 B thetaQ Dq p tau mu), (v899 B thetaQ Dq p tau mu), (v900 B thetaQ Dq p tau mu), (v901 B thetaQ Dq p tau mu), (v902 B thetaQ Dq p tau mu), (v903 B thetaQ Dq p tau mu), (v904 B thetaQ Dq p tau mu), (v905 B thetaQ Dq p tau mu), (v906 B thetaQ Dq p tau mu), (v907 B thetaQ Dq p tau mu), (v908 B thetaQ Dq p tau mu), (v909 B thetaQ Dq p tau mu), (v910 B thetaQ Dq p tau mu), (v911 B thetaQ Dq p tau mu), (v912 B thetaQ Dq p tau mu), (v913 B thetaQ Dq p tau mu), (v914 B thetaQ Dq p tau mu), (v915 B thetaQ Dq p tau mu), (v916 B thetaQ Dq p tau mu), (v917 B thetaQ Dq p tau mu), (v918 B thetaQ Dq p tau mu), (v919 B thetaQ Dq p tau mu), (v920 B thetaQ Dq p tau mu), (v921 B thetaQ Dq p tau mu), (v922 B thetaQ Dq p tau mu), (v923 B thetaQ Dq p tau mu), (v924 B thetaQ Dq p tau mu), (v925 B thetaQ Dq p tau mu), (v926 B thetaQ Dq p tau mu), (v927 B thetaQ Dq p tau mu), (v928 B thetaQ Dq p tau mu), (v929 B thetaQ Dq p tau mu), (v930 B thetaQ Dq p tau mu), (v931 B thetaQ Dq p tau mu), (v932 B thetaQ Dq p tau mu), (v933 B thetaQ Dq p tau mu), (v934 B thetaQ Dq p tau mu), (v935 B thetaQ Dq p tau mu), (v936 B thetaQ Dq p tau mu), (v937 B thetaQ Dq p tau mu), (v938 B thetaQ Dq p tau mu), (v939 B thetaQ Dq p tau mu), (v940 B thetaQ Dq p tau mu), (v941 B thetaQ Dq p tau mu), (v942 B thetaQ Dq p tau mu), (v943 B thetaQ Dq p tau mu), (v944 B thetaQ Dq p tau mu), (v945 B thetaQ Dq p tau mu), (v946 B thetaQ Dq p tau mu), (v947 B thetaQ Dq p tau mu), (v948 B thetaQ Dq p tau mu), (v949 B thetaQ Dq p tau mu), (v950 B thetaQ Dq p tau mu), (v951 B thetaQ Dq p tau mu), (v952 B thetaQ Dq p tau mu), (v953 B thetaQ Dq p tau mu), (v954 B thetaQ Dq p tau mu), (v955 B thetaQ Dq p tau mu), (v956 B thetaQ Dq p tau mu), (v957 B thetaQ Dq p tau mu), (v958 B thetaQ Dq p tau mu), (v959 B thetaQ Dq p tau mu), (v960 B thetaQ Dq p tau mu), (v961 B thetaQ Dq p tau mu), (v962 B thetaQ Dq p tau mu), (v963 B thetaQ Dq p tau mu), (v964 B thetaQ Dq p tau mu), (v965 B thetaQ Dq p tau mu), (v966 B thetaQ Dq p tau mu), (v967 B thetaQ Dq p tau mu), (v968 B thetaQ Dq p tau mu), (v969 B thetaQ Dq p tau mu), (v970 B thetaQ Dq p tau mu), (v971 B thetaQ Dq p tau mu), (v972 B thetaQ Dq p tau mu), (v973 B thetaQ Dq p tau mu), (v974 B thetaQ Dq p tau mu), (v975 B thetaQ Dq p tau mu), (v976 B thetaQ Dq p tau mu), (v977 B thetaQ Dq p tau mu), (v978 B thetaQ Dq p tau mu), (v979 B thetaQ Dq p tau mu), (v980 B thetaQ Dq p tau mu), (v981 B thetaQ Dq p tau mu), (v982 B thetaQ Dq p tau mu), (v983 B thetaQ Dq p tau mu), (v984 B thetaQ Dq p tau mu), (v985 B thetaQ Dq p tau mu), (v986 B thetaQ Dq p tau mu), (v987 B thetaQ Dq p tau mu), (v988 B thetaQ Dq p tau mu), (v989 B thetaQ Dq p tau mu), (v990 B thetaQ Dq p tau mu), (v991 B thetaQ Dq p tau mu), (v992 B thetaQ Dq p tau mu), (v993 B thetaQ Dq p tau mu), (v994 B thetaQ Dq p tau mu), (v995 B thetaQ Dq p tau mu), (v996 B thetaQ Dq p tau mu), (v997 B thetaQ Dq p tau mu), (v998 B thetaQ Dq p tau mu), (v999 B thetaQ Dq p tau mu), (v1000 B thetaQ Dq p tau mu), (v1001 B thetaQ Dq p tau mu), (v1002 B thetaQ Dq p tau mu), (v1003 B thetaQ Dq p tau mu), (v1004 B thetaQ Dq p tau mu), (v1005 B thetaQ Dq p tau mu), (v1006 B thetaQ Dq p tau mu), (v1007 B thetaQ Dq p tau mu), (v1008 B thetaQ Dq p tau mu), (v1009 B thetaQ Dq p tau mu), (v1010 B thetaQ Dq p tau mu), (v1011 B thetaQ Dq p tau mu), (v1012 B thetaQ Dq p tau mu), (v1013 B thetaQ Dq p tau mu), (v1014 B thetaQ Dq p tau mu), (v1015 B thetaQ Dq p tau mu), (v1016 B thetaQ Dq p tau mu), (v1017 B thetaQ Dq p tau mu), (v1018 B thetaQ Dq p tau mu), (v1019 B thetaQ Dq p tau mu), (v1020 B thetaQ Dq p tau mu), (v1021 B thetaQ Dq p tau mu), (v1022 B thetaQ Dq p tau mu), (v1023 B thetaQ Dq p tau mu), (v1024 B thetaQ Dq p tau mu), (v1025 B thetaQ Dq p tau mu), (v1026 B thetaQ Dq p tau mu), (v1027 B thetaQ Dq p tau mu), (v1028 B thetaQ Dq p tau mu), (v1029 B thetaQ Dq p tau mu), (v1030 B thetaQ Dq p tau mu), (v1031 B thetaQ Dq p tau mu), (v1032 B thetaQ Dq p tau mu), (v1033 B thetaQ Dq p tau mu), (v1034 B thetaQ Dq p tau mu), (v1035 B thetaQ Dq p tau mu), (v1036 B thetaQ Dq p tau mu), (v1037 B thetaQ Dq p tau mu), (v1038 B thetaQ Dq p tau mu), (v1039 B thetaQ Dq p tau mu), (v1040 B thetaQ Dq p tau mu), (v1041 B thetaQ Dq p tau mu), (v1042 B thetaQ Dq p tau mu), (v1043 B thetaQ Dq p tau mu), (v1044 B thetaQ Dq p tau mu), (v1045 B thetaQ Dq p tau mu), (v1046 B thetaQ Dq p tau mu), (v1047 B thetaQ Dq p tau mu), (v1048 B thetaQ Dq p tau mu), (v1049 B thetaQ Dq p tau mu), (v1050 B thetaQ Dq p tau mu), (v1051 B thetaQ Dq p tau mu), (v1052 B thetaQ Dq p tau mu), (v1053 B thetaQ Dq p tau mu), (v1054 B thetaQ Dq p tau mu), (v1055 B thetaQ Dq p tau mu), (v1056 B thetaQ Dq p tau mu), (v1057 B thetaQ Dq p tau mu), (v1058 B thetaQ Dq p tau mu), (v1059 B thetaQ Dq p tau mu), (v1060 B thetaQ Dq p tau mu), (v1061 B thetaQ Dq p tau mu), (v1062 B thetaQ Dq p tau mu), (v1063 B thetaQ Dq p tau mu), (v1064 B thetaQ Dq p tau mu), (v1065 B thetaQ Dq p tau mu), (v1066 B thetaQ Dq p tau mu), (v1067 B thetaQ Dq p tau mu), (v1068 B thetaQ Dq p tau mu), (v1069 B thetaQ Dq p tau mu), (v1070 B thetaQ Dq p tau mu), (v1071 B thetaQ Dq p tau mu), (v1072 B thetaQ Dq p tau mu)]) := by sorry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
