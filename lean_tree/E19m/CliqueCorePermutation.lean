import E19m.CliqueCoreRepresentatives

namespace E19CliqueCoreRepresentatives

def arrFn (ci : Fin 15) (j : Fin 6) : Fin 6 :=
  ⟨(corePerm ci.val).getD j.val 0, by
    fin_cases ci <;> fin_cases j <;> decide⟩

def posFn (ci : Fin 15) (x : Fin 6) : Fin 6 :=
  ⟨posList (corePerm ci.val) x.val, by
    fin_cases ci <;> fin_cases x <;> decide⟩

def inputToCanonical (ci : Fin 15) : Fin 6 ≃ Fin 6 where
  toFun := posFn ci
  invFun := arrFn ci
  left_inv x := by
    fin_cases ci <;> fin_cases x <;> decide
  right_inv j := by
    fin_cases ci <;> fin_cases j <;> decide

#print axioms inputToCanonical
end E19CliqueCoreRepresentatives
