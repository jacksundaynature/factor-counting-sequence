import FactorCounting.Depth.Main

open FactorCounting

#print axioms RW.rw_recurs
#print axioms RW.rw_cofinite
#print axioms Depth.depth_recurs
#print axioms Depth.depth_cofinite
#print axioms Depth.depth_cofinite'
#print axioms Depth.theoremS1'
#check @Depth.depth_cofinite'

#eval (List.range 40).map (Depth.depth 1)
#eval (List.range 40).map (Depth.depth 2)
#eval (List.range 40).map (Depth.depth 3)
