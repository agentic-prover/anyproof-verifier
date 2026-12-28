export function shipping(cents: number): number {
  return cents < 5000 ? 499 : 0;
}
