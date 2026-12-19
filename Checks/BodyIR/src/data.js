// Object and array literals, destructuring, defaults, classes, spread and optional chaining.
function point(x, y = 0, ...rest) {
  const p = { x, y, sum: x + y, ["k" + x]: 1, get norm() { return x * x + y * y; }, ...rest };
  return [p, , ...rest, p.sum];
}

function unpack({ a, b: [first, second = 2] = [], ...others }, [head, , ...tail]) {
  let [c = a, d] = tail;
  ({ a: c, d } = others);
  [c, d] = [d, c];
  for (const { key, value = null } of others.entries ?? []) c = key;
  try {
    return head;
  } catch ({ message }) {
    return message;
  }
}

function lookup(config, key) {
  return config?.items?.[key]?.value ?? config?.fallback?.(key) ?? null;
}

function shapes(radius) {
  class Shape {
    static count = 0;
    #name = "shape";
    constructor(name) {
      this.#name = name;
      Shape.count++;
    }
    get name() { return this.#name; }
    area() { return 0; }
    static { Shape.count = 0; }
  }
  const Circle = class extends Shape {
    radius = radius;
    area() { return 3 * this.radius * this.radius; }
  };
  return new Circle("circle").area();
}
