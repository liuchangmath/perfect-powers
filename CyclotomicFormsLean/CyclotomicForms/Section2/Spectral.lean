import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.SpectralBound.Inequality

open OAI.NumberTheory.Beal

theorem CyclotomicForms.Section2.global_comparison : Cyclic.Global Cyclic.Shape.Local :=
  Cyclic.global_of_spectral @Spectral.inequality Cyclic.localBridge
