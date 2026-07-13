import Tablet.Preamble

-- [TABLET NODE: EndpointSidePrefixEventKind]
inductive EndpointSidePrefixEventKind : Type where
-- BODY
  | initialSector
  | ordinarySideSlot
  | bendConnector
  | nonBetaCrossing
  | sameBetaLeftSlot
  | sameBetaInputSlot
  | sameBetaBypassCore
  | sameBetaOutputSlot
  | sameBetaRightSlot
  | terminalIncomingSlot
  | terminalAccessStep
