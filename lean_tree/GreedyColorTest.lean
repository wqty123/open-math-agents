import CycRawPlane512
import BitplaneCyclicColoringCompute

open BitplaneCyclicColoringCompute

theorem greedy512OK : cyclicBigPlaneOKOfRawGreedy CycRawPlaneW.full CycRawPlaneW.rawBigPlanes CycRawPlaneW.permDigitPlanes = true := by
  decide +kernel
